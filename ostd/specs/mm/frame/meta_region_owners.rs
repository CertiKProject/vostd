use vstd::{atomic::*, prelude::*};
use vstd_extra::{cast_ptr::Repr, ownership::*, raw_ptr::ExposedPointsTo};

use crate::specs::{arch::*, mm::frame::mapping::*};

use super::{meta_owners::MetaSlotOwner, *};
use crate::mm::{
    Paddr,
    frame::{
        linked_list::Link,
        meta::{AnyFrameMeta, META_SLOT_SIZE, MetaSlot, REF_COUNT_MAX, mapping::frame_to_meta},
    },
    kspace::FRAME_METADATA_RANGE,
};
use core::ops::Range;

verus! {

/// Represents the ownership of the meta-frame memory region.
/// # Verification Design
/// ## Slot owners and permissions
/// Every metadata slot has its owner ([`MetaSlotOwner`]) tracked by the `slot_owners` map at all times.
/// Likewise, every slot has an permission stored in `slots`.
#[verifier::ext_equal]
pub tracked struct MetaRegionOwners {
    pub slots: Map<int, &'static ExposedPointsTo<MetaSlot>>,
    pub slot_owners: Map<int, MetaSlotOwner>,
    /// The parentage authority: the paddr-keyed map that page table node
    /// tickets ([`PtParentage`]) are minted from.
    ///
    /// Here because this is the exclusive ghost state already threaded
    /// through every frame allocation, so a node can be given its ticket
    /// where it is born and no new serialization is introduced. A key is
    /// present exactly while some page table node at that address is alive,
    /// so two tickets naming one address are the same ticket -- which is
    /// what makes a locked collection of nodes a tree rather than a DAG.
    ///
    /// [`PtParentage`]: crate::specs::mm::page_table::arena_tree::PtParentage
    pub parentage: vstd::resource::map::GhostMapAuth<Paddr, nat>,
}

impl Inv for MetaRegionOwners {
    open spec fn inv(self) -> bool {
        &&& {
            // Keep the map-membership trigger: callers frequently expose a
            // slot-owner lookup without mentioning the `contains` wrapper.
            forall|i: int|
                0 <= i < max_meta_slots() <==> #[trigger] self.slot_owners.contains_key(i)
        }
        &&& {
            forall|i: int| #[trigger]
                self.slot_owners.contains_key(i) ==> self.slots.contains_key(i)
        }
        &&& { forall|i: int| #[trigger] self.slots.contains_key(i) ==> 0 <= i < max_meta_slots() }
        &&& {
            forall|i: int| #[trigger]
                self.slots.contains_key(i) ==> {
                    &&& self.slot_owners[i].inv()
                    &&& self.slots[i].is_init()
                    &&& self.slots[i].addr() == index_to_meta(i)
                    &&& self.slots[i].value().wf(self.slot_owners[i])
                    &&& self.slot_owners[i].slot_vaddr == self.slots[i].addr()
                }
        }
    }
}

impl MetaRegionOwners {
    /// The authority that this region's page table node tickets come from.
    pub open spec fn parentage_auth(self) -> vstd::resource::Loc {
        self.parentage.id()
    }

    /// Mints the parentage ticket of a page table node freshly allocated at
    /// `paddr`, for a node at flat-tree level `level`.
    ///
    /// Takes the whole region because minting is the act of recording that
    /// `paddr` is now a live page table node: the ticket and the key are
    /// created together, and only the holder of the region can do it.
    ///
    /// Freshness is the caller's to prove. Deriving it from this region's
    /// invariant would mean stating there that a key exists exactly while a
    /// live page table node sits at that address -- which is true, and is
    /// what makes a physical address reusable, but it puts a release
    /// obligation on every path that returns a slot to unused. `UniqueFrame`
    /// is generic over its metadata and so instantiates at
    /// `PageTablePageMeta`, so those paths really can be holding a node's
    /// ticket and cannot discharge it locally. That belongs with
    /// [`Self::tracked_release_parentage`] and the frame teardown paths, not
    /// here.
    pub proof fn tracked_mint_parentage(
        tracked &mut self,
        paddr: Paddr,
        level: nat,
    ) -> (tracked res: crate::specs::mm::page_table::arena_tree::PtParentage)
        requires
            !old(self).parentage@.contains_key(paddr),
        ensures
            *final(self) == (MetaRegionOwners { parentage: final(self).parentage, ..*old(self) }),
            final(self).parentage_auth() == old(self).parentage_auth(),
            final(self).parentage@ == old(self).parentage@.insert(paddr, level),
            res.auth() == final(self).parentage_auth(),
            res.paddr() == paddr,
            res.level() == level,
    {
        crate::specs::mm::page_table::arena_tree::PtParentage::tracked_new(
            &mut self.parentage,
            paddr,
            level,
        )
    }

    /// Hands a node's ticket back, retiring its key.
    ///
    /// The dual of [`Self::tracked_mint_parentage`], and the reason a
    /// physical address can be reused: the ticket is linear, so a node that
    /// dies can only do so by giving up the right to be anyone's child.
    pub proof fn tracked_release_parentage(
        tracked &mut self,
        tracked ticket: crate::specs::mm::page_table::arena_tree::PtParentage,
    )
        requires
            ticket.auth() == old(self).parentage_auth(),
        ensures
            *final(self) == (MetaRegionOwners { parentage: final(self).parentage, ..*old(self) }),
            final(self).parentage_auth() == old(self).parentage_auth(),
            final(self).parentage@ == old(self).parentage@.remove(ticket.paddr()),
    {
        ticket.tracked_into_auth(&mut self.parentage);
    }

    /// Returns whether the slot permission and its corresponding owner are both present.
    pub open spec fn contains(self, index: int) -> bool {
        &&& self.slot_owners.contains_key(index)
        &&& self.slots.contains_key(index)
    }

    pub open spec fn insert_slot_owner(self, paddr: Paddr, owner: MetaSlotOwner) -> Self {
        let index = frame_to_index(paddr);
        Self { slot_owners: self.slot_owners.insert(index, owner), ..self }
    }

    pub open spec fn ref_count(self, i: int) -> (res: u64)
        recommends
            0 <= i < max_meta_slots(),
    {
        self.slot_owners[i].ref_count()
    }

    pub open spec fn paddr_range_not_mapped(self, range: Range<Paddr>) -> bool
        recommends
            range.start < range.end < MAX_PADDR,
    {
        forall|paddr: Paddr|
            #![trigger frame_to_index(paddr)]
            (range.start <= paddr < range.end && paddr % PAGE_SIZE == 0) ==> self.slot_owner(
                paddr,
            ).paths_in_pt.is_empty()
    }

    pub proof fn lemma_contains_valid_frame_paddr(self, paddr: usize)
        requires
            valid_frame_paddr(paddr),
            self.inv(),
        ensures
            self.contains(frame_to_index(paddr)),
    {
        CurrentArch::lemma_model_requirements();
        assert(paddr % PAGE_SIZE == 0 && paddr < MAX_PADDR);
    }

    /// Rertuns the `MetaSlotOwner`, indexed by frame paddr.
    pub open spec fn slot_owner(self, paddr: Paddr) -> MetaSlotOwner {
        self.slot_owners[frame_to_index(paddr)]
    }

    /// Borrows the metadata slot permission, indexed by frame paddr.
    pub proof fn tracked_borrow_slot(
        tracked &self,
        paddr: Paddr,
    ) -> tracked &'static ExposedPointsTo<MetaSlot>
        requires
            valid_frame_paddr(paddr),
            self.inv(),
        returns
            self.slots[frame_to_index(paddr)],
    {
        self.lemma_contains_valid_frame_paddr(paddr);
        *self.slots.tracked_borrow(frame_to_index(paddr))
    }

    /// Borrows the `MetaSlotOwner`, indexed by frame paddr.
    pub proof fn tracked_borrow_slot_owner(tracked &self, paddr: Paddr) -> tracked &MetaSlotOwner
        requires
            valid_frame_paddr(paddr),
            self.inv(),
        returns
            self.slot_owner(paddr),
    {
        self.lemma_contains_valid_frame_paddr(paddr);
        self.slot_owners.tracked_borrow(frame_to_index(paddr))
    }

    /// Mutably borrows the `MetaSlotOwner`, indexed by frame paddr.
    pub proof fn tracked_borrow_mut_slot_owner(tracked &mut self, paddr: Paddr) -> (tracked ret:
        &mut MetaSlotOwner)
        requires
            valid_frame_paddr(paddr),
            self.inv(),
        ensures
            *ret == old(self).slot_owner(paddr),
            *final(self) == old(self).insert_slot_owner(paddr, *final(ret)),
    {
        self.lemma_contains_valid_frame_paddr(paddr);
        self.slot_owners.tracked_borrow_mut(frame_to_index(paddr))
    }

    /// The metadata region transition of claiming a currently shared slot.
    pub open spec fn inc_frame_reference_region_spec(self, paddr: Paddr, post: Self) -> bool {
        let idx = frame_to_index(paddr);
        let pre_owner = self.slot_owners[idx];
        let post_owner = post.slot_owners[idx];
        {
            &&& post.ref_count(idx) == self.ref_count(idx) + 1
            &&& post_owner.ref_count_perm.id() == pre_owner.ref_count_perm.id()
            &&& post_owner.metadata_perm.id() == pre_owner.metadata_perm.id()
            &&& post_owner.metadata_perm.frac() + 1 == pre_owner.metadata_perm.frac()
            &&& post_owner.metadata_perm@ == pre_owner.metadata_perm@
            &&& post_owner.in_list_perm == pre_owner.in_list_perm
            &&& post_owner.slot_vaddr == pre_owner.slot_vaddr
            &&& post_owner.usage == pre_owner.usage
            &&& post_owner.paths_in_pt == pre_owner.paths_in_pt
            &&& post =~= self.insert_slot_owner(paddr, post_owner)
        }
    }
}

} // verus!
