//! A tree of page-table nodes whose edges are linear tickets, over ostd's own
//! arena of locks.
//!
//! | piece | where |
//! |---|---|
//! | a node's identity | its [`PtLockConst`], whose `key` is its physical address |
//! | a node's lock | `PageTablePageMeta::lock`, in the metadata region |
//! | a node's contents | the [`PtBundle`], in its lock or held by a thread |
//! | a parent-to-child edge | a [`PtParentage`] ticket, in the slot's `EntryOwner` |
//! | the shape, as a tree | [`PtShape`] — a [`TreeNode`] of [`PtPlace`]s |
//! | which locks a thread holds | [`Guards`], keyed by metadata-slot address |
//!
//! # The arena is ostd's
//!
//! There is no lock array here. The locks live one per `PageTablePageMeta` in
//! the metadata region, addressed through a node's physical address
//! ([`slot_vaddr_of`]), and [`Guards`] already records which a thread holds
//! and what each one's constant is. [`arena_holds`] is the whole of what this
//! layer needs from the arena.
//!
//! # The edge is a resource
//!
//! Each node is created with exactly one [`PtParentage`] ticket. Installing it
//! into a parent's bundle ([`tracked_install`]) *is* the edge; withdrawing it
//! ([`tracked_remove_edge`]) detaches the node, which keeps its own lock and
//! goes on being lockable. Acyclicity and the depth bound follow from
//! `tracked_install` demanding `child.level == parent.level + 1`, with levels
//! fixed at creation.
//!
//! [`tickets_match`] ties each ticket to the PTE model's
//! [`LockedValue::child_key`], so a holder cannot change where a slot points
//! without moving the matching ticket. Together with [`tickets_complete`] and
//! [`tickets_from`] it is part of [`PtBundle::inv_bundle`], so the lock
//! ([`PtLockPred`]) promises it: a bundle's tickets travel *inside* the
//! bundle into its lock, and whatever the atomic invariant does not say about
//! them is forgotten when the lock is next taken.
//!
//! None of the three is in `NodeOwner::holds`, and they cannot all be --
//! rewiring a slot moves its token and its `child_key` at different moments,
//! so one of them is always broken in between. A holder owes all three back
//! by the time the bundle returns to its lock; see
//! [`PtBundle::inv_bundle`] and [`tickets_wf_except`] for the hole it works
//! through.
//!
//! The authority tickets are minted from
//! ([`MetaRegionOwners::parentage`]) is recorded in each node's
//! [`PtLockConst`], because a parent that locks a child has no local way to
//! tell that the child answers to the same authority as its own tickets --
//! and [`tree_wf`] needs exactly that to treat what it holds as a tree.
//!
//! # Where a ticket lives
//!
//! A node's ticket rides in the `EntryOwner` of the slot that points at it,
//! beside `node_permission`, and the two come and go together:
//! `EntryOwner::inv` ties `parentage is Some` to `node_permission is Some`,
//! and `EntryOwner::metaregion_sound` ties the ticket to the region's
//! authority and to that authority's key set.
//!
//! So a ticket exists exactly while some PTE points at the node, which is
//! what a [`PtParentage`] means. `Child::into_pte` mints one
//! ([`MetaRegionOwners::tracked_mint_parentage`]) as a slot takes ownership
//! of a child; `Child::from_pte` retires it
//! ([`MetaRegionOwners::tracked_release_parentage`]) as the slot gives that
//! ownership up. Those are the only two places a node's parentage changes
//! hands, which is why the wiring is confined to them.
//!
//! This is what dissolves the question of where a *parentless* node's ticket
//! lives: **it has none.** A node fresh out of `PageTableNode::alloc`, and a
//! node detached into a `PageTableFrag`, are both unticketed, and that
//! absence is readable from `regions` alone -- no lock, no tree walk. It is
//! also what makes minting fresh: `Child::wf` already requires
//! `node_permission is None` of an uninstalled child, `inv` turns that into
//! "holds no ticket", and
//! [`MetaRegionOwners::lemma_no_parentage_from_key`] turns *that* into
//! `no_parentage_at`, because the parentage invariant admits only
//! page-aligned keys and `frame_to_index` is injective on those.
//!
//! One parent per node needs nothing extra: a [`PtParentage`] is a points-to
//! on the parentage authority keyed by physical address, so two of them for
//! one node are impossible by that resource's own disjointness.
//!
//! # Rewiring a slot
//!
//! A ticket enters and leaves its parent's bundle in two steps, because the
//! two things it must agree with move at different times:
//!
//! 1. `NodeOwner::tracked_take_slot_node` takes the child's counted token
//!    *and* its ticket out together, leaving the slot ticket-free. The ticket
//!    goes to `Child::from_pte`, which retires it.
//! 2. `Child::into_pte` mints the replacement, and
//!    `NodeOwner::tracked_put_slot_node` puts the new token in -- but not the
//!    ticket, because `child_key` still names the old child.
//! 3. `PageTableNode::write_pte` writes the PTE and installs the ticket in
//!    the same step, which is the only moment at which they can be made to
//!    agree. It is the one route into [`PtBundle::tickets`].
//!
//! [`tickets_wf_except`] is the state between 1 and 3: everything holds but
//! the one slot being rewired, which holds no ticket.
//!
//! The payoff is that `lock_range` now delivers a [`tree_wf`] tree rather
//! than only the ticket-free [`bundles_wf`]: every grafted child's slot is
//! known to hold that child's edge. That follows from [`tickets_complete`]
//! and `PageTableOwner::pt_edge_at`, which forces a grafted child's
//! `node_permission` to be `Some` -- so a slot that has a child owns its
//! token, and a slot that owns a token holds its ticket.
//!
//! [`PtLockPred`]: crate::specs::mm::frame::meta_owners::PtLockPred
//! [`MetaRegionOwners::parentage`]: crate::specs::mm::frame::meta_region_owners::MetaRegionOwners::parentage
//! [`MetaRegionOwners::tracked_mint_parentage`]: crate::specs::mm::frame::meta_region_owners::MetaRegionOwners::tracked_mint_parentage
//! [`MetaRegionOwners::tracked_release_parentage`]: crate::specs::mm::frame::meta_region_owners::MetaRegionOwners::tracked_release_parentage
//! [`MetaRegionOwners::lemma_no_parentage_from_key`]: crate::specs::mm::frame::meta_region_owners::MetaRegionOwners::lemma_no_parentage_from_key
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::map::{GhostMapAuth, GhostPointsTo};
use vstd_extra::ghost_tree::{TreeNode, TreePath};
use vstd_extra::ownership::Inv;
use vstd_extra::prelude::TreeNodeValue;
use vstd_extra::resource::flat_tree::LockedValue;
use vstd_extra::resource::ghost_resource::excl::UniqueToken;

use crate::specs::mm::frame::mapping::{frame_to_index, index_to_meta};
use crate::specs::mm::frame::meta_owners::{PtLockConst, PtLockPayload};
use crate::specs::mm::page_table::node::Guards;

use crate::specs::arch::{NR_ENTRIES, NR_LEVELS};

use crate::mm::{Paddr, Vaddr};

verus! {

broadcast use vstd_extra::ghost_tree::group_ghost_tree_lemmas;

/// The metadata-slot address of the node at `paddr` — where its lock is.
pub open spec fn slot_vaddr_of(paddr: Paddr) -> Vaddr {
    index_to_meta(frame_to_index(paddr))
}

/// The arena holds this node's lock, and this thread has it.
///
/// This is all the tree layer asks of the arena: ostd's [`Guards`] already
/// records the slot address and the lock constant. A node's identity *is* its
/// [`PtLockConst`], whose `key` is its physical address.
pub open spec fn arena_holds(guards: Guards, id: PtLockConst) -> bool {
    guards.holds(slot_vaddr_of(id.key), id)
}

/// The exclusive right for the node at a physical address to be some parent's
/// child, carrying that node's level.
///
/// A points-to on the parentage authority, keyed by physical address. Two of
/// them at one authority have distinct keys ([`GhostPointsTo::disjoint`]), so
/// **one parent per paddr** is free: no separate ticket location is needed,
/// because the paddr already identifies the node uniquely.
pub tracked struct PtParentage {
    tracked points_to: GhostPointsTo<Paddr, nat>,
}

impl PtParentage {
    /// The parentage authority this ticket came from.
    pub closed spec fn auth(self) -> Loc {
        self.points_to.id()
    }

    /// The node this ticket is for.
    pub closed spec fn paddr(self) -> Paddr {
        self.points_to.key()
    }

    /// That node's level.
    pub closed spec fn level(self) -> nat {
        self.points_to.value()
    }

    /// **One parent per node.** Two tickets from the same authority never
    /// name the same physical address.
    pub proof fn lemma_unique(tracked &mut self, tracked other: &Self)
        requires
            old(self).auth() == other.auth(),
        ensures
            final(self).auth() == old(self).auth(),
            final(self).paddr() == old(self).paddr(),
            final(self).level() == old(self).level(),
            final(self).paddr() != other.paddr(),
    {
        self.points_to.disjoint(&other.points_to);
    }

    /// Returns the ticket to its authority, retiring the key.
    pub proof fn tracked_into_auth(tracked self, tracked auth: &mut GhostMapAuth<Paddr, nat>)
        requires
            self.auth() == old(auth).id(),
        ensures
            final(auth).id() == old(auth).id(),
            final(auth)@ == old(auth)@.remove(self.paddr()),
    {
        auth.delete_points_to(self.points_to);
    }

    /// Mints the ticket of a fresh node at `paddr`.
    pub proof fn tracked_new(
        tracked auth: &mut GhostMapAuth<Paddr, nat>,
        paddr: Paddr,
        level: nat,
    ) -> (tracked res: Self)
        requires
            !old(auth)@.contains_key(paddr),
        ensures
            final(auth).id() == old(auth).id(),
            final(auth)@ == old(auth)@.insert(paddr, level),
            res.auth() == final(auth).id(),
            res.paddr() == paddr,
            res.level() == level,
    {
        let tracked points_to = auth.insert(paddr, level);
        PtParentage { points_to }
    }
}

/// Everything the lock of one page-table node hands over at once: its
/// payload, the tickets of the children its PTEs point to, and a token whose
/// location ties this bundle to that one lock.
///
/// Structurally this is `flat_tree::NodeCell` plus the tickets: identity is
/// *derived* ([`Self::lock_const`]), not stored, and [`Self::inv_bundle`] is
/// that cell's `inv_cell` verbatim. So a bundle with no tickets is
/// observationally the cell it replaces, and the ticket obligations live in
/// [`tickets_match`] and [`tickets_from`], carried by [`tree_wf`].
pub tracked struct PtBundle {
    tracked token: UniqueToken,
    tracked value: PtLockPayload,
    tracked tickets: Map<int, PtParentage>,
    ghost level: nat,
}

impl PtBundle {
    pub closed spec fn value(self) -> PtLockPayload {
        self.value
    }

    pub closed spec fn loc(self) -> Loc {
        self.token.id()
    }

    pub closed spec fn level(self) -> nat {
        self.level
    }

    pub closed spec fn tickets(self) -> Map<int, PtParentage> {
        self.tickets
    }

    pub open spec fn key(self) -> Paddr {
        self.value().key()
    }

    /// This node's identity, derived exactly as `flat_tree::NodeCell` does.
    pub open spec fn lock_const(self) -> PtLockConst {
        PtLockConst {
            loc: self.loc(),
            level: self.level(),
            key: self.value().key(),
            consts: self.value().consts(),
        }
    }

    /// Where this node's child tickets came from.
    pub open spec fn auth(self) -> Loc {
        self.value().parentage_auth
    }

    /// Whether this node's PTE at slot `i` points at a child node.
    pub open spec fn has_edge(self, i: int) -> bool {
        self.tickets().contains_key(i)
    }

    /// The physical address slot `i` points at, if any.
    pub open spec fn edge(self, i: int) -> Option<Paddr> {
        if self.has_edge(i) {
            Some(self.tickets()[i].paddr())
        } else {
            None
        }
    }

    /// What the lock promises about a bundle at rest.
    ///
    /// Node-local: `flat_tree::NodeCell::inv_cell` plus the two ticket
    /// properties that survive a lock/unlock cycle. Those have to be here
    /// rather than only in [`tree_wf`], because a bundle's tickets travel
    /// *inside* the bundle into the lock: whatever the atomic invariant does
    /// not say about them is forgotten when the lock is taken.
    ///
    /// All three ticket properties are here, and none is in
    /// `NodeOwner::holds`. They cannot all be: [`tickets_complete`] ties a
    /// ticket to the slot's counted token, which moves with
    /// `tracked_put_slot_node`, while [`tickets_match`] ties it to the PTE
    /// model's `child_key`, which moves with `write_pte` -- so a holder
    /// rewiring a slot necessarily breaks one of them in between. What it
    /// owes is to have restored all of them by the time the bundle goes
    /// back in its lock, which is exactly what `inv_bundle` is for.
    pub open spec fn inv_bundle(self) -> bool {
        &&& self.value().inv(self.level())
        &&& self.level() < NR_LEVELS
        &&& self.level() + 1 == NR_LEVELS ==> forall|i: int|
            0 <= i < NR_ENTRIES ==> (#[trigger] self.value().child_key(i)) is None
        &&& tickets_from(self)
        &&& tickets_complete(self)
        &&& tickets_match(self)
    }

    /// Reads the payload.
    pub proof fn tracked_borrow_value(tracked &self) -> (tracked res: &PtLockPayload)
        returns
            self.value(),
    {
        &self.value
    }

    /// The bundle with its payload replaced, keeping identity and tickets.
    pub closed spec fn with_value(self, v: PtLockPayload) -> Self {
        PtBundle { value: v, ..self }
    }

    pub proof fn lemma_with_value(self, v: PtLockPayload, w: PtLockPayload)
        ensures
            self.with_value(self.value()) == self,
            self.with_value(v).with_value(w) == self.with_value(w),
            self.with_value(v).value() == v,
            self.with_value(v).loc() == self.loc(),
            self.with_value(v).level() == self.level(),
            self.with_value(v).tickets() == self.tickets(),
    {
    }

    /// Mutably borrows the payload, as the cell this replaces does.
    ///
    /// The caller owes [`inv_bundle`](Self::inv_bundle) and, where the tree
    /// requires it, [`tickets_match`]: changing a `child_key` without moving
    /// the matching ticket leaves the bundle unassemblable.
    pub proof fn tracked_borrow_mut_value(tracked &mut self) -> (tracked res: &mut PtLockPayload)
        ensures
            *res == old(self).value(),
            final(self).value() == *final(res),
            final(self).loc() == old(self).loc(),
            final(self).level() == old(self).level(),
            final(self).tickets() == old(self).tickets(),
            *final(self) == old(self).with_value(final(self).value()),
    {
        &mut self.value
    }

    /// The payload replaced, in tracked form.
    proof fn tracked_with_value(tracked self, tracked v: PtLockPayload) -> (tracked res: Self)
        ensures
            res == self.with_value(v),
    {
        PtBundle { value: v, ..self }
    }

    /// Takes slot `i`'s ticket out of the bundle, leaving the slot edgeless.
    ///
    /// The payload is untouched, so on its own this breaks
    /// [`tickets_match`]: the caller owes a matching `child_key` update
    /// through [`Self::tracked_borrow_mut_value`] before the bundle can be
    /// assembled again. Paired with it by
    /// `NodeOwner::tracked_take_slot_node`, which moves the child's counted
    /// token in the same step.
    pub proof fn tracked_take_ticket(tracked &mut self, i: int) -> (tracked res: Option<
        PtParentage,
    >)
        ensures
            res == if old(self).has_edge(i) {
                Some(old(self).tickets()[i])
            } else {
                None
            },
            final(self).tickets() == old(self).tickets().remove(i),
            !final(self).has_edge(i),
            final(self).value() == old(self).value(),
            final(self).loc() == old(self).loc(),
            final(self).level() == old(self).level(),
            final(self).lock_const() == old(self).lock_const(),
            forall|j: int| j != i ==> #[trigger] final(self).edge(j) == old(self).edge(j),
    {
        let tracked res = if self.tickets.contains_key(i) {
            Some(self.tickets.tracked_remove(i))
        } else {
            None
        };
        assert(self.tickets() =~= old(self).tickets().remove(i));
        res
    }

    /// Puts `t` into slot `i`, which has no ticket. The dual of
    /// [`Self::tracked_take_ticket`], with the same obligation on the
    /// payload.
    pub proof fn tracked_put_ticket(tracked &mut self, i: int, tracked t: Option<PtParentage>)
        requires
            // Passing `None` is a no-op, so it needs no empty slot: a
            // prop-only PTE write hands the slot's ticket straight back.
            t is Some ==> !old(self).has_edge(i),
        ensures
            final(self).tickets() == if t is Some {
                old(self).tickets().insert(i, t->Some_0)
            } else {
                old(self).tickets()
            },
            final(self).edge(i) == match t {
                Some(x) => Some(x.paddr()),
                None => old(self).edge(i),
            },
            final(self).value() == old(self).value(),
            final(self).loc() == old(self).loc(),
            final(self).level() == old(self).level(),
            final(self).lock_const() == old(self).lock_const(),
            forall|j: int| j != i ==> #[trigger] final(self).edge(j) == old(self).edge(j),
    {
        let ghost t0 = t;
        if t is Some {
            self.tickets.tracked_insert(i, t.tracked_unwrap());
            assert(self.tickets() =~= old(self).tickets().insert(i, t0->Some_0));
        } else {
            assert(self.tickets() =~= old(self).tickets());
        }
    }

    /// Creates the bundle of a fresh node, with no tickets.
    pub proof fn tracked_new(tracked value: PtLockPayload, level: nat) -> (tracked res: Self)
        ensures
            res.value() == value,
            res.level() == level,
            res.tickets() == Map::<int, PtParentage>::empty(),
            forall|i: int| !#[trigger] res.has_edge(i),
    {
        PtBundle { token: UniqueToken::alloc(()), value, tickets: Map::tracked_empty(), level }
    }

    /// Two bundles never share a lock location.
    pub proof fn lemma_distinct(tracked &mut self, tracked other: &Self)
        ensures
            *final(self) == *old(self),
            final(self).loc() != other.loc(),
    {
        self.token.validate_with_other(&other.token);
    }
}

/// Every ticket this bundle holds names the node its PTE model points to, one
/// level down, so a holder cannot rewire a ticketed slot without moving the
/// ticket.
///
/// One-directional on purpose. A slot may point at a page table node without
/// a ticket for it: a *borrowed* slot -- a user page table's kernel half --
/// points at a node another page table owns, whose ticket answers to that
/// page table's authority. What [`tree_wf`] requires instead is that every
/// *grafted* child be ticketed, which is what makes the subtree a holder
/// actually has a tree. Slots it has not descended into need nothing.
///
/// Not part of [`PtBundle::inv_bundle`]: a lock's atomic invariant says
/// nothing about tickets, so this is required of *assembled* trees
/// ([`tree_wf`]) rather than of bundles at rest. A holder that writes a PTE
/// without moving a ticket breaks nothing until it tries to assemble.
pub open spec fn tickets_match(b: PtBundle) -> bool {
    forall|i: int|
        #![trigger b.tickets().contains_key(i)]
        b.has_edge(i) ==> {
            &&& 0 <= i < NR_ENTRIES
            &&& b.value().child_key(i) == b.edge(i)
            &&& b.tickets()[i].level() == b.level() + 1
        }
}

/// Installs `child` as this node's slot `i`: the ticket becomes the edge.
///
/// Needing `&mut PtBundle` means needing the node's lock, so this is local —
/// no claim on the arena, no global invariant opened. The payload must record
/// the new edge in the same step.
pub proof fn tracked_install(
    tracked parent: &mut PtBundle,
    i: int,
    tracked child: PtParentage,
    tracked new_value: PtLockPayload,
)
    requires
        old(parent).inv_bundle(),
        0 <= i < NR_ENTRIES,
        old(parent).level() + 1 < NR_LEVELS,
        !old(parent).has_edge(i),
        child.auth() == old(parent).auth(),
        child.level() == old(parent).level() + 1,
        new_value.consts() == old(parent).value().consts(),
        new_value.key() == old(parent).value().key(),
        new_value.parentage_auth == old(parent).value().parentage_auth,
        new_value.inv(old(parent).level()),
        new_value.child_key(i) == Some(child.paddr()),
        forall|j: int|
            j != i ==> #[trigger] new_value.child_key(j) == old(parent).value().child_key(j),
        // Installing an edge is also the slot taking its child's counted
        // token: [`tickets_complete`] ties the two, so the new payload must
        // record that, and leave every other slot's as it was.
        new_value.slot_auth@[i].node is Some,
        forall|j: int|
            0 <= j < NR_ENTRIES && j != i ==> ((#[trigger] new_value.slot_auth@[j]).node is Some)
                == (old(parent).value().slot_auth@[j].node is Some),
    ensures
        final(parent).lock_const() == old(parent).lock_const(),
        final(parent).loc() == old(parent).loc(),
        final(parent).value() == new_value,
        final(parent).tickets() == old(parent).tickets().insert(i, child),
        final(parent).edge(i) == Some(child.paddr()),
        forall|j: int| j != i ==> #[trigger] final(parent).edge(j) == old(parent).edge(j),
        final(parent).auth() == old(parent).auth(),
        final(parent).inv_bundle(),
{
    parent.tickets.tracked_insert(i, child);
    parent.value = new_value;
    assert(parent.tickets() =~= old(parent).tickets().insert(i, child));
    assert(tickets_complete(*parent)) by {
        assert forall|j: int| #[trigger]
            parent.tickets().contains_key(j) implies 0 <= j < NR_ENTRIES
                && parent.value().slot_auth@[j].node is Some by {
            if j != i {
                assert(old(parent).tickets().contains_key(j));
            }
        }
        assert forall|j: int|
            0 <= j < NR_ENTRIES && (#[trigger] parent.value().slot_auth@[j]).node
                is Some implies parent.tickets().contains_key(j) by {
            if j != i {
                assert(old(parent).value().slot_auth@[j].node is Some);
            }
        }
    }
    assert(tickets_from(*parent)) by {
        assert forall|j: int|
            0 <= j < NR_ENTRIES && #[trigger] parent.has_edge(
                j,
            ) implies parent.tickets()[j].auth() == parent.auth() by {
            if j != i {
                assert(old(parent).has_edge(j));
            }
        }
    }
}

/// Withdraws slot `i`'s edge, handing back the child's ticket. The child is
/// now detached; its lock and bundle are untouched.
pub proof fn tracked_remove_edge(
    tracked parent: &mut PtBundle,
    i: int,
    tracked new_value: PtLockPayload,
) -> (tracked res: PtParentage)
    requires
        old(parent).inv_bundle(),
        old(parent).has_edge(i),
        old(parent).tickets()[i].auth() == old(parent).auth(),
        new_value.consts() == old(parent).value().consts(),
        new_value.key() == old(parent).value().key(),
        new_value.parentage_auth == old(parent).value().parentage_auth,
        new_value.inv(old(parent).level()),
        new_value.child_key(i) is None,
        forall|j: int|
            j != i ==> #[trigger] new_value.child_key(j) == old(parent).value().child_key(j),
        // Withdrawing an edge gives the child's counted token back too.
        new_value.slot_auth@[i].node is None,
        forall|j: int|
            0 <= j < NR_ENTRIES && j != i ==> ((#[trigger] new_value.slot_auth@[j]).node is Some)
                == (old(parent).value().slot_auth@[j].node is Some),
    ensures
        res == old(parent).tickets()[i],
        res.auth() == old(parent).auth(),
        res.paddr() == old(parent).edge(i)->0,
        final(parent).lock_const() == old(parent).lock_const(),
        final(parent).loc() == old(parent).loc(),
        final(parent).value() == new_value,
        final(parent).tickets() == old(parent).tickets().remove(i),
        !final(parent).has_edge(i),
        forall|j: int| j != i ==> #[trigger] final(parent).edge(j) == old(parent).edge(j),
        final(parent).auth() == old(parent).auth(),
        final(parent).inv_bundle(),
{
    let tracked res = parent.tickets.tracked_remove(i);
    parent.value = new_value;
    assert(parent.tickets() =~= old(parent).tickets().remove(i));
    assert(tickets_complete(*parent)) by {
        assert forall|j: int| #[trigger]
            parent.tickets().contains_key(j) implies 0 <= j < NR_ENTRIES
                && parent.value().slot_auth@[j].node is Some by {
            assert(old(parent).tickets().contains_key(j));
        }
        assert forall|j: int|
            0 <= j < NR_ENTRIES && (#[trigger] parent.value().slot_auth@[j]).node
                is Some implies parent.tickets().contains_key(j) by {
            assert(j != i);
            assert(old(parent).value().slot_auth@[j].node is Some);
        }
    }
    assert(tickets_from(*parent)) by {
        assert forall|j: int|
            0 <= j < NR_ENTRIES && #[trigger] parent.has_edge(
                j,
            ) implies parent.tickets()[j].auth() == parent.auth() by {
            assert(old(parent).has_edge(j));
        }
    }
    res
}

} // verus!
verus! {

impl Inv for PtBundle {
    open spec fn inv(self) -> bool {
        true
    }
}

impl TreeNodeValue<NR_LEVELS> for PtBundle {
    open spec fn la_inv(self, lv: nat) -> bool {
        self.level() == lv
    }

    /// **The edge relation.** A present child is the node this bundle's PTE
    /// model names, so [`TreeNode::inv`] on a [`PtHeldTree`] already carries
    /// the structural agreement that `flat_tree::tree_wf_at` states by hand.
    ///
    /// Deliberately in terms of `child_key` and not [`PtBundle::edge`]: a
    /// bundle with no tickets must still be able to have children, or a
    /// tree of them would be unbuildable. [`tickets_match`] is what ties the
    /// PTE model back to the tickets, and it is required of assembled trees.
    open spec fn rel_children(self, index: int, child: Option<Self>) -> bool {
        match child {
            Some(c) => self.value().child_key(index) == Some(c.key()),
            None => true,
        }
    }
}

/// A subtree of held page-table bundles, as an ordinary ghost tree.
pub type PtHeldTree = TreeNode<PtBundle, NR_ENTRIES, NR_LEVELS>;

/// Every ticket this bundle holds came from the authority the bundle records.
///
/// Not part of [`PtBundle::inv_bundle`]: like [`tickets_match`] it is a
/// property of the tickets, which a lock's atomic invariant says nothing
/// about, so [`tree_wf`] is where it is required.
pub open spec fn tickets_from(b: PtBundle) -> bool {
    forall|i: int|
        0 <= i < NR_ENTRIES && #[trigger] b.has_edge(i) ==> b.tickets()[i].auth() == b.auth()
}

/// What a holder has while it is rewiring slot `i`: every ticket is still
/// right, and every slot but `i` still has the ticket its token entitles it
/// to -- but `i` holds none, because its ticket has been taken out and its
/// replacement is not installed until the PTE is written.
///
/// This is the state between `NodeOwner::tracked_take_slot_node` and
/// `PageTableNode::write_pte`. It exists because [`tickets_complete`] and
/// [`tickets_match`] cannot both hold throughout a rewiring: the former ties
/// a ticket to the slot's counted token, which moves first, and the latter
/// ties it to `child_key`, which moves last. Keeping slot `i` ticket-free in
/// between satisfies [`tickets_match`] vacuously there, and this predicate
/// records the one hole in [`tickets_complete`].
pub open spec fn tickets_wf_except(b: PtBundle, i: int) -> bool {
    &&& !b.has_edge(i)
    &&& forall|j: int| #[trigger]
        b.tickets().contains_key(j) ==> {
            &&& 0 <= j < NR_ENTRIES
            &&& b.value().slot_auth@[j].node is Some
            &&& b.value().child_key(j) == b.edge(j)
            &&& b.tickets()[j].level() == b.level() + 1
        }
    &&& forall|j: int|
        0 <= j < NR_ENTRIES && j != i && (#[trigger] b.value().slot_auth@[j]).node is Some
            ==> b.tickets().contains_key(j)
}

/// Both assembled-ticket clauses survive any change that leaves the tickets,
/// which slots own a child token, and the PTE model alone -- a `nr_children`
/// write, or a frame permission moving in or out of a slot.
pub proof fn lemma_tickets_wf_preserved(b0: PtBundle, b1: PtBundle)
    requires
        tickets_match(b0),
        tickets_complete(b0),
        b1.tickets() == b0.tickets(),
        b1.level() == b0.level(),
        forall|j: int|
            0 <= j < NR_ENTRIES ==> #[trigger] b1.value().child_key(j)
                == b0.value().child_key(j),
        forall|j: int|
            0 <= j < NR_ENTRIES ==> ((#[trigger] b1.value().slot_auth@[j]).node is Some)
                == (b0.value().slot_auth@[j].node is Some),
    ensures
        tickets_match(b1),
        tickets_complete(b1),
{
    assert forall|j: int|
        #![trigger b1.tickets().contains_key(j)]
        b1.has_edge(j) implies {
        &&& 0 <= j < NR_ENTRIES
        &&& b1.value().child_key(j) == b1.edge(j)
        &&& b1.tickets()[j].level() == b1.level() + 1
    } by {
        assert(b0.has_edge(j));
    }
    assert forall|j: int|
        0 <= j < NR_ENTRIES && (#[trigger] b1.value().slot_auth@[j]).node
            is Some implies b1.tickets().contains_key(j) by {
        assert(b0.value().slot_auth@[j].node is Some);
    }
}

/// An assembled bundle whose slot `i` happens to hold no ticket is already
/// mid-rewiring for that slot -- what a PTE write on a frame or absent slot
/// starts from.
pub proof fn lemma_tickets_wf_except_from_wf(b: PtBundle, i: int)
    requires
        tickets_match(b),
        tickets_complete(b),
        !b.has_edge(i),
    ensures
        tickets_wf_except(b, i),
{
}

/// [`tickets_match`] survives rewiring one slot, once both the PTE write and
/// the ticket install have landed.
///
/// A holder breaks it for one slot in between; this is what it uses to show
/// it has put the slot back together before the bundle returns to its lock.
pub proof fn lemma_tickets_match_one_slot(b0: PtBundle, b1: PtBundle, i: int)
    requires
        tickets_match(b0),
        0 <= i < NR_ENTRIES,
        b1.level() == b0.level(),
        forall|j: int| j != i ==> #[trigger] b1.edge(j) == b0.edge(j),
        forall|j: int|
            0 <= j < NR_ENTRIES && j != i ==> #[trigger] b1.value().child_key(j)
                == b0.value().child_key(j),
        forall|j: int|
            j != i && #[trigger] b1.has_edge(j) ==> b1.tickets()[j] == b0.tickets()[j],
        b1.has_edge(i) ==> {
            &&& b1.value().child_key(i) == b1.edge(i)
            &&& b1.tickets()[i].level() == b1.level() + 1
        },
    ensures
        tickets_match(b1),
{
    assert forall|j: int|
        #![trigger b1.tickets().contains_key(j)]
        b1.has_edge(j) implies {
        &&& 0 <= j < NR_ENTRIES
        &&& b1.value().child_key(j) == b1.edge(j)
        &&& b1.tickets()[j].level() == b1.level() + 1
    } by {
        if j != i {
            assert(b0.has_edge(j));
        }
    }
}

/// A slot holds its child's parentage ticket exactly while it holds that
/// child's counted token.
///
/// The ticket and the token are two halves of one ownership: a slot that
/// owns the node it points at holds both, and a slot that holds neither owns
/// nothing it points at -- an absent slot, a mapped frame, or a *borrowed*
/// sub-table that another page table owns. `NodeOwner::tracked_take_slot_node`
/// and `tracked_put_slot_node` move the two together, which is why this
/// never breaks.
///
/// This is the clause that makes ticketing non-vacuous. A grafted child has
/// `node_permission is Some` (`PageTableOwner::pt_edge_at`), which is the
/// slot snapshot's `node`, so every grafted child's slot is ticketed -- what
/// [`tree_wf_at`] asks for.
pub open spec fn tickets_complete(b: PtBundle) -> bool {
    &&& forall|i: int| #[trigger]
        b.tickets().contains_key(i) ==> 0 <= i < NR_ENTRIES
            && b.value().slot_auth@[i].node is Some
    &&& forall|i: int|
        0 <= i < NR_ENTRIES && (#[trigger] b.value().slot_auth@[i]).node is Some
            ==> b.tickets().contains_key(i)
}

/// Every bundle in the tree is unlockable.
///
/// The edges are not mentioned: [`PtBundle::rel_children`] states them, so
/// [`TreeNode::inv`] already governs them. See [`lemma_tree_edge`].
/// Every bundle is unlockable and ticket-consistent, every grafted child is
/// the node its parent's PTE model points to ([`TreeNode::inv`]), and the
/// whole tree's tickets come from one authority -- which is what makes
/// [`PtParentage::lemma_unique`] applicable across it, and so what makes this
/// a tree rather than a DAG.
pub open spec fn tree_wf_at(t: PtHeldTree, depth: nat) -> bool
    decreases depth,
{
    &&& t.inv()
    &&& t.value().inv_bundle()
    &&& tickets_match(t.value())
    &&& tickets_from(t.value())
    &&& depth > 0 ==> forall|i: int|
        0 <= i < NR_ENTRIES && #[trigger] t.has_child(i) ==> {
            &&& t.value().has_edge(i)
            &&& t.child(i).value().auth() == t.value().auth()
            &&& tree_wf_at(t.child(i), (depth - 1) as nat)
        }
}

pub open spec fn tree_wf(t: PtHeldTree) -> bool {
    tree_wf_at(t, (NR_LEVELS - t.value().level()) as nat)
}

/// [`tree_wf_at`] with the ticket obligations dropped: every bundle is
/// unlockable and every grafted child is the node its parent's PTE model
/// points to (the latter via [`TreeNode::inv`]).
///
/// This is `flat_tree::tree_wf_at` verbatim, and it is what the page table
/// requires of a held subtree while tickets are still unpopulated.
/// [`lemma_tree_wf_bundles`] is the one-way implication.
pub open spec fn bundles_wf_at(t: PtHeldTree, depth: nat) -> bool
    decreases depth,
{
    &&& t.inv()
    &&& t.value().inv_bundle()
    &&& depth > 0 ==> forall|i: int|
        0 <= i < NR_ENTRIES && #[trigger] t.has_child(i) ==> bundles_wf_at(
            t.child(i),
            (depth - 1) as nat,
        )
}

pub open spec fn bundles_wf(t: PtHeldTree) -> bool {
    bundles_wf_at(t, (NR_LEVELS - t.value().level()) as nat)
}

/// A ticketed tree is in particular a well-formed tree of bundles.
pub proof fn lemma_tree_wf_bundles_at(t: PtHeldTree, depth: nat)
    requires
        tree_wf_at(t, depth),
    ensures
        bundles_wf_at(t, depth),
    decreases depth,
{
    if depth > 0 {
        assert forall|i: int|
            0 <= i < NR_ENTRIES && #[trigger] t.has_child(i) implies bundles_wf_at(
            t.child(i),
            (depth - 1) as nat,
        ) by {
            lemma_tree_wf_bundles_at(t.child(i), (depth - 1) as nat);
        }
    }
}

pub proof fn lemma_tree_wf_bundles(t: PtHeldTree)
    requires
        tree_wf(t),
    ensures
        bundles_wf(t),
{
    lemma_tree_wf_bundles_at(t, (NR_LEVELS - t.value().level()) as nat);
}

/// The edge relation, recovered from the tree's own invariant.
pub proof fn lemma_tree_edge(t: PtHeldTree, i: int)
    requires
        tree_wf(t),
        0 <= i < NR_ENTRIES,
        t.has_child(i),
        t.value().level() + 1 < NR_LEVELS,
    ensures
        t.value().edge(i) == Some(t.child(i).value().lock_const().key),
        t.child(i).value().level() == t.value().level() + 1,
{
    assert(t.inv());
    assert(t.value().la_inv(t.level()));
    assert(t.inv_children());
    assert(t.child(i).level() == t.level() + 1);
    assert(tree_wf_at(t.child(i), (NR_LEVELS - t.value().level() - 1) as nat));
    assert(t.child(i).inv());
    assert(t.child(i).value().la_inv(t.child(i).level()));
}

/// Which nodes of a held tree are in scope, by path from its root.
///
/// A page table locks a virtual-address range, which covers only part of the
/// subtree under the node it starts from, so completeness is asked of the
/// part in range. See `va_scope` for the range form.
pub type Scope = spec_fn(TreePath<NR_ENTRIES>) -> bool;

/// Every path is in the full scope.
pub open spec fn full_scope() -> Scope {
    |p: TreePath<NR_ENTRIES>| true
}

pub broadcast proof fn lemma_full_scope(p: TreePath<NR_ENTRIES>)
    ensures
        #[trigger] full_scope()(p),
{
}

/// Every edge in scope below here has been grafted: the thread holds all of
/// the subtree that is in scope.
pub open spec fn complete_on_at(
    t: PtHeldTree,
    scope: Scope,
    path: TreePath<NR_ENTRIES>,
    depth: nat,
) -> bool
    decreases depth,
{
    depth > 0 ==> forall|i: int|
        0 <= i < NR_ENTRIES && scope(path.push_tail(i)) ==> {
            &&& (#[trigger] t.value().has_edge(i) <==> t.has_child(i))
            &&& t.has_child(i) ==> complete_on_at(
                t.child(i),
                scope,
                path.push_tail(i),
                (depth - 1) as nat,
            )
        }
}

pub open spec fn complete_on(t: PtHeldTree, scope: Scope) -> bool {
    complete_on_at(t, scope, TreePath::new(Seq::empty()), (NR_LEVELS - t.value().level()) as nat)
}

/// Holding everything is holding everything in any scope.
pub proof fn lemma_complete_on_weaken(
    t: PtHeldTree,
    scope: Scope,
    path: TreePath<NR_ENTRIES>,
    depth: nat,
)
    requires
        complete_on_at(t, full_scope(), path, depth),
    ensures
        complete_on_at(t, scope, path, depth),
    decreases depth,
{
    if depth > 0 {
        assert forall|i: int| 0 <= i < NR_ENTRIES && scope(path.push_tail(i)) implies {
            &&& (#[trigger] t.value().has_edge(i) <==> t.has_child(i))
            &&& t.has_child(i) ==> complete_on_at(
                t.child(i),
                scope,
                path.push_tail(i),
                (depth - 1) as nat,
            )
        } by {
            assert(full_scope()(path.push_tail(i)));
            assert(t.value().has_edge(i) <==> t.has_child(i));
            if t.has_child(i) {
                assert(complete_on_at(
                    t.child(i),
                    full_scope(),
                    path.push_tail(i),
                    (depth - 1) as nat,
                ));
                lemma_complete_on_weaken(t.child(i), scope, path.push_tail(i), (depth - 1) as nat);
            }
        }
    }
}

/// A held tree with no children and no edges is complete in any scope.
pub proof fn lemma_leaf_complete(t: PtHeldTree, scope: Scope)
    requires
        forall|i: int| 0 <= i < NR_ENTRIES ==> !#[trigger] t.has_child(i),
        forall|i: int| 0 <= i < NR_ENTRIES ==> !#[trigger] t.value().has_edge(i),
    ensures
        complete_on(t, scope),
{
}

proof fn tracked_none_seq<A>(n: nat) -> (tracked res: Seq<Option<A>>)
    ensures
        res == Seq::new(n, |i| None::<A>),
    decreases n,
{
    if n == 0 {
        let tracked res = Seq::tracked_empty();
        assert(res =~= Seq::new(n, |i| None::<A>));
        res
    } else {
        let tracked mut res = tracked_none_seq((n - 1) as nat);
        res.tracked_push(None);
        assert(res =~= Seq::new(n, |i| None::<A>));
        res
    }
}

/// A single held bundle, as a one-node held tree.
pub proof fn tracked_leaf(tracked bundle: PtBundle) -> (tracked res: PtHeldTree)
    requires
        NR_ENTRIES > 0,
        bundle.inv_bundle(),
        tickets_match(bundle),
        tickets_from(bundle),
    ensures
        res.value() == bundle,
        res.level() == bundle.level(),
        forall|i: int| 0 <= i < NR_ENTRIES ==> !#[trigger] res.has_child(i),
        tree_wf(res),
{
    let ghost lv = bundle.level();
    let tracked children = tracked_none_seq(NR_ENTRIES as nat);
    let tracked res = PtHeldTree::tracked_new(bundle, lv, children);
    assert(res.inv());
    res
}

/// Grafts a held child subtree under slot `i` of a held parent subtree.
pub proof fn tracked_graft(
    tracked parent: PtHeldTree,
    i: int,
    tracked child: PtHeldTree,
) -> (tracked res: PtHeldTree)
    requires
        tree_wf(parent),
        tree_wf(child),
        0 <= i < NR_ENTRIES,
        !parent.has_child(i),
        parent.value().edge(i) == Some(child.value().lock_const().key),
        child.value().level() == parent.value().level() + 1,
        child.value().auth() == parent.value().auth(),
    ensures
        res == parent.insert(i, child),
        tree_wf(res),
{
    let ghost depth = (NR_LEVELS - parent.value().level()) as nat;
    let ghost old_children = parent.children();
    let ghost lv = parent.level();
    let tracked (value, mut children) = parent.tracked_into_parts();
    let tracked _ = children.tracked_remove(i);
    children.tracked_insert(i, Some(child));
    assert(children =~= old_children.update(i, Some(child)));
    let tracked res = PtHeldTree::tracked_new(value, lv, children);
    assert(res == parent.insert(i, child));
    assert(res.inv());
    assert forall|j: int| 0 <= j < NR_ENTRIES && #[trigger] res.has_child(j) implies {
        &&& res.value().has_edge(j)
        &&& res.child(j).value().auth() == res.value().auth()
        &&& tree_wf_at(res.child(j), (depth - 1) as nat)
    } by {
        if j != i {
            assert(parent.has_child(j));
        }
    }
    assert(tickets_from(res.value()));
    res
}

/// Detaches the held child subtree at slot `i`. The edge is untouched: the
/// parent's ticket still names the child, so it can be grafted back.
pub proof fn tracked_detach(tracked parent: PtHeldTree, i: int) -> (tracked res: (
    PtHeldTree,
    PtHeldTree,
))
    requires
        tree_wf(parent),
        0 <= i < NR_ENTRIES,
        parent.has_child(i),
    ensures
        res.0 == parent.remove(i),
        res.1 == parent.child(i),
        tree_wf(res.0),
        tree_wf(res.1),
        parent.value().edge(i) == Some(res.1.value().lock_const().key),
        res.1.value().level() == parent.value().level() + 1,
        res.1.value().auth() == parent.value().auth(),
        res.0.value().auth() == parent.value().auth(),
{
    let ghost depth = (NR_LEVELS - parent.value().level()) as nat;
    let ghost old_children = parent.children();
    let ghost lv = parent.level();
    let tracked (value, mut children) = parent.tracked_into_parts();
    let tracked child = children.tracked_remove(i).tracked_unwrap();
    children.tracked_insert(i, None);
    assert(children =~= old_children.update(i, None));
    let tracked rest = PtHeldTree::tracked_new(value, lv, children);
    assert(rest == parent.remove(i));
    assert(rest.inv());
    assert forall|j: int| 0 <= j < NR_ENTRIES && #[trigger] rest.has_child(j) implies {
        &&& rest.value().has_edge(j)
        &&& rest.child(j).value().auth() == rest.value().auth()
        &&& tree_wf_at(rest.child(j), (depth - 1) as nat)
    } by {
        assert(parent.has_child(j));
    }
    assert(parent.inv());
    assert(parent.value().la_inv(parent.level()));
    assert(child.level() == parent.level() + 1);
    assert(child.inv());
    assert(child.value().la_inv(child.level()));
    assert(tree_wf_at(child, (depth - 1) as nat));
    (rest, child)
}

/// Turns a childless held tree back into its bundle, ready to be unlocked.
pub proof fn tracked_into_bundle(tracked t: PtHeldTree) -> (tracked res: PtBundle)
    requires
        tree_wf(t),
        forall|i: int| 0 <= i < NR_ENTRIES ==> !#[trigger] t.has_child(i),
    ensures
        res == t.value(),
        res.inv_bundle(),
{
    let tracked (value, _children) = t.tracked_into_parts();
    value
}

} // verus!
verus! {

/// The node `path` leads to within a held tree, if every step is held.
pub open spec fn held_seek(t: PtHeldTree, path: TreePath<NR_ENTRIES>) -> Option<PtHeldTree>
    decreases path.len(),
{
    if path.is_empty() {
        Some(t)
    } else {
        let (hd, tl) = path.pop_head();
        if 0 <= hd < NR_ENTRIES && t.has_child(hd) {
            held_seek(t.child(hd), tl)
        } else {
            None
        }
    }
}

pub proof fn lemma_held_seek_empty(t: PtHeldTree, path: TreePath<NR_ENTRIES>)
    requires
        path.is_empty(),
    ensures
        held_seek(t, path) == Some(t),
{
}

pub proof fn lemma_held_seek_step(t: PtHeldTree, path: TreePath<NR_ENTRIES>)
    requires
        !path.is_empty(),
        0 <= path.pop_head().0 < NR_ENTRIES,
        t.has_child(path.pop_head().0),
    ensures
        held_seek(t, path) == held_seek(t.child(path.pop_head().0), path.pop_head().1),
{
}

/// **The mutation gate.** Replaces the payload at the root of an assembled
/// held tree.
///
/// The only public route to changing a payload: [`PtBundle`]'s fields are
/// private and it exposes only [`PtBundle::tracked_borrow_value`]. A thread
/// that has merely taken locks cannot modify anything — it must assemble what
/// it holds into a [`tree_wf`] tree that is [`complete_on`] for the scope it
/// means to modify.
///
/// Contents may change; edges may not. Rewiring a slot goes through
/// [`tracked_install`]/[`tracked_remove_edge`], which move the ticket in the
/// same step.
pub proof fn tracked_update_root(
    tracked t: PtHeldTree,
    tracked new_value: PtLockPayload,
    scope: Scope,
) -> (tracked res: PtHeldTree)
    requires
        tree_wf(t),
        complete_on(t, scope),
        new_value.consts() == t.value().value().consts(),
        new_value.key() == t.value().value().key(),
        new_value.parentage_auth == t.value().value().parentage_auth,
        new_value.inv(t.value().level()),
        forall|i: int|
            0 <= i < NR_ENTRIES ==> #[trigger] new_value.child_key(i)
                == t.value().value().child_key(i),
        // Edges may not change, so neither may which slots own a child
        // token: [`tickets_complete`] ties the two together.
        forall|i: int|
            0 <= i < NR_ENTRIES ==> ((#[trigger] new_value.slot_auth@[i]).node is Some)
                == (t.value().value().slot_auth@[i].node is Some),
    ensures
        tree_wf(res),
        complete_on(res, scope),
        res.level() == t.level(),
        res.value().lock_const() == t.value().lock_const(),
        res.value().tickets() == t.value().tickets(),
        res.value().value() == new_value,
        res.children() == t.children(),
{
    let ghost original = t;
    let ghost lv = t.level();
    assert(original.value().inv_bundle());
    let tracked (bundle, children) = t.tracked_into_parts();
    let tracked bundle = bundle.tracked_with_value(new_value);
    let ghost nb = bundle;
    assert(nb.lock_const() == original.value().lock_const());
    assert(nb.loc() == original.value().loc());
    assert(nb.tickets() == original.value().tickets());
    assert(nb.level() == original.value().level());
    assert forall|i: int| nb.has_edge(i) implies {
        &&& 0 <= i < NR_ENTRIES
        &&& nb.tickets()[i].auth() == nb.auth()
        &&& nb.tickets()[i].level() == nb.level() + 1
        &&& nb.value().child_key(i) == nb.edge(i)
    } by {
        assert(original.value().has_edge(i));
    }
    assert(nb.inv_bundle());
    assert(tickets_match(nb));
    let tracked res = PtHeldTree::tracked_new(bundle, lv, children);
    assert(res.children() =~= original.children());
    assert(res.value() == nb);
    assert(res.inv()) by {
        assert(original.inv());
    }
    let ghost depth = (NR_LEVELS - res.value().level()) as nat;
    assert forall|i: int| 0 <= i < NR_ENTRIES && #[trigger] res.has_child(i) implies {
        &&& res.value().has_edge(i)
        &&& res.child(i).value().auth() == res.value().auth()
        &&& tree_wf_at(res.child(i), (depth - 1) as nat)
    } by {
        assert(original.has_child(i));
    }
    assert(complete_on_at(res, scope, TreePath::new(Seq::empty()), depth)) by {
        let p0 = TreePath::<NR_ENTRIES>::new(Seq::empty());
        assert forall|i: int| 0 <= i < NR_ENTRIES && scope(p0.push_tail(i)) implies {
            &&& (#[trigger] res.value().has_edge(i) <==> res.has_child(i))
            &&& res.has_child(i) ==> complete_on_at(
                res.child(i),
                scope,
                p0.push_tail(i),
                (depth - 1) as nat,
            )
        } by {
            assert(original.value().has_edge(i) <==> original.has_child(i));
        }
    }
    res
}

/// Reads the payload of the node `path` leads to. Available without
/// [`complete_on`]: descending to find more locks needs reads, not writes.
pub proof fn tracked_borrow_at<'a>(
    tracked t: &'a PtHeldTree,
    path: TreePath<NR_ENTRIES>,
) -> (tracked res: &'a PtLockPayload)
    requires
        t.inv(),
        path.inv(),
        held_seek(*t, path) is Some,
    ensures
        *res == held_seek(*t, path)->0.value().value(),
    decreases path.len(),
{
    if path.is_empty() {
        t.tracked_borrow_value().tracked_borrow_value()
    } else {
        let (hd, tl) = path.pop_head();
        assert(t.child(hd).inv());
        let tracked child = t.tracked_borrow_child(hd);
        tracked_borrow_at(child, tl)
    }
}

/// A node's place in the tree: which arena node it is, and whose child.
///
/// Pure ghost data — no [`PtParentage`] ticket, so holding a place carries
/// knowledge of the shape and no permission to change it.
pub ghost struct PtPlace {
    pub id: PtLockConst,
    pub parent: Option<PtLockConst>,
    pub slot: int,
}

impl Inv for PtPlace {
    /// Nothing node-local: the level relation is already carried by
    /// [`TreeNode::inv_children`] together with [`PtPlace::la_inv`].
    open spec fn inv(self) -> bool {
        true
    }
}

impl TreeNodeValue<NR_LEVELS> for PtPlace {
    open spec fn la_inv(self, lv: nat) -> bool {
        self.id.level == lv
    }

    /// **Parentage.** A present child records *this* node as its parent, in
    /// the slot it occupies, so [`TreeNode::inv`] on a [`PtShape`] governs
    /// the parent-child relation outright.
    open spec fn rel_children(self, index: int, child: Option<Self>) -> bool {
        match child {
            Some(c) => c.parent == Some(self.id) && c.slot == index,
            None => true,
        }
    }
}

/// The page table's shape, as a tree: a snapshot naming arena nodes and
/// recording parentage.
///
/// Ghost data, freely duplicable, so holding one blocks nobody; authority
/// over the shape stays with the [`PtParentage`] tickets, and a snapshot may
/// go stale once they move.
pub type PtShape = TreeNode<PtPlace, NR_ENTRIES, NR_LEVELS>;

pub open spec fn shape_of_at(
    t: PtHeldTree,
    parent: Option<PtLockConst>,
    slot: int,
    depth: nat,
) -> PtShape
    decreases depth,
{
    TreeNode::new(
        PtPlace { id: t.value().lock_const(), parent, slot },
        t.value().level(),
        Seq::new(
            NR_ENTRIES as nat,
            |i: int|
                if depth > 0 && 0 <= i < NR_ENTRIES && t.has_child(i) {
                    Some(
                        shape_of_at(
                            t.child(i),
                            Some(t.value().lock_const()),
                            i,
                            (depth - 1) as nat,
                        ),
                    )
                } else {
                    None
                },
        ),
    )
}

pub open spec fn shape_of(t: PtHeldTree) -> PtShape {
    shape_of_at(t, None, 0, (NR_LEVELS - t.value().level()) as nat)
}

/// **Parentage, read out of the tree's own invariant.**
pub proof fn lemma_shape_parent(s: PtShape, i: int)
    requires
        s.inv(),
        0 <= i < NR_ENTRIES,
        s.has_child(i),
        s.value().id.level + 1 < NR_LEVELS,
    ensures
        s.child(i).value().parent == Some(s.value().id),
        s.child(i).value().slot == i,
        s.child(i).value().id.level == s.value().id.level + 1,
{
    assert(<PtPlace as TreeNodeValue<NR_LEVELS>>::la_inv(s.value(), s.level()));
    assert(s.inv_children());
    assert(s.child(i).inv());
    assert(<PtPlace as TreeNodeValue<NR_LEVELS>>::la_inv(s.child(i).value(), s.child(i).level()));
}

pub proof fn lemma_shape_of_at_fields(
    t: PtHeldTree,
    parent: Option<PtLockConst>,
    slot: int,
    depth: nat,
)
    ensures
        shape_of_at(t, parent, slot, depth).value() == (PtPlace {
            id: t.value().lock_const(),
            parent,
            slot,
        }),
        shape_of_at(t, parent, slot, depth).level() == t.value().level(),
        shape_of_at(t, parent, slot, depth).children().len() == NR_ENTRIES,
{
}

pub proof fn lemma_shape_of_at_child(
    t: PtHeldTree,
    parent: Option<PtLockConst>,
    slot: int,
    depth: nat,
    i: int,
)
    requires
        0 <= i < NR_ENTRIES,
    ensures
        shape_of_at(t, parent, slot, depth).has_child(i) <==> (depth > 0 && t.has_child(i)),
        (depth > 0 && t.has_child(i)) ==> shape_of_at(t, parent, slot, depth).child(i)
            == shape_of_at(t.child(i), Some(t.value().lock_const()), i, (depth - 1) as nat),
{
}

/// A held tree's shape is a well-formed [`PtShape`] — parentage and all.
pub proof fn lemma_shape_of_at_inv(
    t: PtHeldTree,
    parent: Option<PtLockConst>,
    slot: int,
    depth: nat,
)
    requires
        tree_wf(t),
        depth == NR_LEVELS - t.value().level(),
        parent matches Some(p) ==> p.level + 1 == t.value().level(),
    ensures
        shape_of_at(t, parent, slot, depth).inv(),
    decreases depth,
{
    let s = shape_of_at(t, parent, slot, depth);
    assert(t.inv());
    assert(t.value().la_inv(t.level()));
    assert(s.children().len() == NR_ENTRIES);
    if t.value().level() == NR_LEVELS - 1 {
        assert forall|i: int| 0 <= i < NR_ENTRIES implies (#[trigger] s.children()[i]) is None by {
            assert(!t.has_child(i));
        }
    } else {
        assert forall|i: int| 0 <= i < NR_ENTRIES implies match #[trigger] s.children()[i] {
            Some(c) => {
                &&& c.level() == s.level() + 1
                &&& <PtPlace as TreeNodeValue<NR_LEVELS>>::rel_children(
                    s.value(),
                    i,
                    Some(c.value()),
                )
                &&& c.inv()
            },
            None => true,
        } by {
            if t.has_child(i) {
                assert(t.child(i).level() == t.level() + 1);
                assert(t.child(i).inv());
                assert(t.child(i).value().la_inv(t.child(i).level()));
                assert(tree_wf_at(t.child(i), (depth - 1) as nat));
                lemma_shape_of_at_inv(
                    t.child(i),
                    Some(t.value().lock_const()),
                    i,
                    (depth - 1) as nat,
                );
            }
        }
    }
}

pub proof fn lemma_shape_of_inv(t: PtHeldTree)
    requires
        tree_wf(t),
    ensures
        shape_of(t).inv(),
{
    lemma_shape_of_at_inv(t, None, 0, (NR_LEVELS - t.value().level()) as nat);
}

} // verus!
verus! {

/// Installs a fresh child under the root of a held tree: the ticket goes into
/// the root's bundle and the child's subtree is grafted in the same step.
pub proof fn tracked_install_child(
    tracked t: PtHeldTree,
    i: int,
    tracked child: PtHeldTree,
    tracked ticket: PtParentage,
    tracked new_value: PtLockPayload,
    scope: Scope,
) -> (tracked res: PtHeldTree)
    requires
        tree_wf(t),
        complete_on(t, scope),
        tree_wf(child),
        complete_on_at(
            child,
            scope,
            TreePath::new(seq![i]),
            (NR_LEVELS - child.value().level()) as nat,
        ),
        0 <= i < NR_ENTRIES,
        t.value().level() + 1 < NR_LEVELS,
        !t.value().has_edge(i),
        !t.has_child(i),
        ticket.auth() == t.value().auth(),
        ticket.paddr() == child.value().lock_const().key,
        child.value().auth() == t.value().auth(),
        ticket.level() == child.value().level(),
        child.value().level() == t.value().level() + 1,
        new_value.consts() == t.value().value().consts(),
        new_value.key() == t.value().value().key(),
        new_value.parentage_auth == t.value().value().parentage_auth,
        new_value.inv(t.value().level()),
        new_value.child_key(i) == Some(ticket.paddr()),
        forall|j: int|
            j != i ==> #[trigger] new_value.child_key(j) == t.value().value().child_key(j),
        new_value.slot_auth@[i].node is Some,
        forall|j: int|
            0 <= j < NR_ENTRIES && j != i ==> ((#[trigger] new_value.slot_auth@[j]).node is Some)
                == (t.value().value().slot_auth@[j].node is Some),
    ensures
        tree_wf(res),
        complete_on(res, scope),
        res.level() == t.level(),
        res.value().lock_const() == t.value().lock_const(),
        res.value().value() == new_value,
        res.has_child(i),
        res.child(i) == child,
        res.value().has_edge(i),
        res.value().edge(i) == Some(child.value().lock_const().key),
        forall|j: int| j != i ==> #[trigger] res.value().edge(j) == t.value().edge(j),
        forall|j: int| j != i ==> #[trigger] res.children()[j] == t.children()[j],
{
    let ghost original = t;
    let ghost lv = t.level();
    let ghost old_children = t.children();
    let tracked (mut bundle, mut children) = t.tracked_into_parts();
    tracked_install(&mut bundle, i, ticket, new_value);
    let tracked _ = children.tracked_remove(i);
    children.tracked_insert(i, Some(child));
    assert(children =~= old_children.update(i, Some(child)));
    let tracked res = PtHeldTree::tracked_new(bundle, lv, children);
    assert(res.inv());
    assert(tickets_from(res.value())) by {
        assert forall|j: int|
            0 <= j < NR_ENTRIES && #[trigger] res.value().has_edge(
                j,
            ) implies res.value().tickets()[j].auth() == res.value().auth() by {
            if j != i {
                assert(original.value().has_edge(j));
            }
        }
    }
    let ghost depth = (NR_LEVELS - res.value().level()) as nat;
    assert forall|j: int| 0 <= j < NR_ENTRIES && #[trigger] res.has_child(j) implies {
        &&& res.value().has_edge(j)
        &&& res.child(j).value().auth() == res.value().auth()
        &&& tree_wf_at(res.child(j), (depth - 1) as nat)
    } by {
        if j != i {
            assert(original.has_child(j));
        }
    }
    assert(complete_on_at(res, scope, TreePath::new(Seq::empty()), depth)) by {
        let p0 = TreePath::<NR_ENTRIES>::new(Seq::empty());
        assert forall|j: int| 0 <= j < NR_ENTRIES && scope(p0.push_tail(j)) implies {
            &&& (#[trigger] res.value().has_edge(j) <==> res.has_child(j))
            &&& res.has_child(j) ==> complete_on_at(
                res.child(j),
                scope,
                p0.push_tail(j),
                (depth - 1) as nat,
            )
        } by {
            if j != i {
                assert(original.value().has_edge(j) <==> original.has_child(j));
            } else {
                assert(p0.push_tail(i) == TreePath::<NR_ENTRIES>::new(seq![i]));
            }
        }
    }
    res
}

/// Removes the root's child at slot `i`, returning the detached subtree and
/// its ticket. The subtree is now stray: every bundle in it keeps its lock.
pub proof fn tracked_remove_child(
    tracked t: PtHeldTree,
    i: int,
    tracked new_value: PtLockPayload,
    scope: Scope,
) -> (tracked res: (PtHeldTree, PtHeldTree, PtParentage))
    requires
        tree_wf(t),
        complete_on(t, scope),
        0 <= i < NR_ENTRIES,
        t.has_child(i),
        new_value.consts() == t.value().value().consts(),
        new_value.key() == t.value().value().key(),
        new_value.parentage_auth == t.value().value().parentage_auth,
        new_value.inv(t.value().level()),
        new_value.child_key(i) is None,
        forall|j: int|
            j != i ==> #[trigger] new_value.child_key(j) == t.value().value().child_key(j),
        new_value.slot_auth@[i].node is None,
        forall|j: int|
            0 <= j < NR_ENTRIES && j != i ==> ((#[trigger] new_value.slot_auth@[j]).node is Some)
                == (t.value().value().slot_auth@[j].node is Some),
    ensures
        tree_wf(res.0),
        complete_on(res.0, scope),
        res.0.level() == t.level(),
        res.0.value().lock_const() == t.value().lock_const(),
        res.0.value().value() == new_value,
        !res.0.has_child(i),
        !res.0.value().has_edge(i),
        res.1 == t.child(i),
        tree_wf(res.1),
        res.2.auth() == t.value().auth(),
        res.2.paddr() == res.1.value().lock_const().key,
        forall|j: int| j != i ==> #[trigger] res.0.value().edge(j) == t.value().edge(j),
        forall|j: int| j != i ==> #[trigger] res.0.children()[j] == t.children()[j],
{
    let ghost original = t;
    let ghost depth = (NR_LEVELS - t.value().level()) as nat;
    let ghost lv = t.level();
    let ghost old_children = t.children();
    let tracked (rest, child) = tracked_detach(t, i);
    let tracked (mut bundle, mut children) = rest.tracked_into_parts();
    let tracked ticket = tracked_remove_edge(&mut bundle, i, new_value);
    let tracked res = PtHeldTree::tracked_new(bundle, lv, children);
    assert(res.children() =~= old_children.update(i, None));
    assert(res.inv()) by {
        assert(rest.inv());
    }
    assert(tickets_from(res.value())) by {
        assert forall|j: int|
            0 <= j < NR_ENTRIES && #[trigger] res.value().has_edge(
                j,
            ) implies res.value().tickets()[j].auth() == res.value().auth() by {
            assert(original.value().has_edge(j));
        }
    }
    assert forall|j: int| 0 <= j < NR_ENTRIES && #[trigger] res.has_child(j) implies {
        &&& res.value().has_edge(j)
        &&& res.child(j).value().auth() == res.value().auth()
        &&& tree_wf_at(res.child(j), (depth - 1) as nat)
    } by {
        assert(rest.has_child(j));
    }
    assert(complete_on_at(res, scope, TreePath::new(Seq::empty()), depth)) by {
        let p0 = TreePath::<NR_ENTRIES>::new(Seq::empty());
        assert forall|j: int| 0 <= j < NR_ENTRIES && scope(p0.push_tail(j)) implies {
            &&& (#[trigger] res.value().has_edge(j) <==> res.has_child(j))
            &&& res.has_child(j) ==> complete_on_at(
                res.child(j),
                scope,
                p0.push_tail(j),
                (depth - 1) as nat,
            )
        } by {
            if j != i {
                assert(original.value().has_edge(j) <==> original.has_child(j));
            }
        }
    }
    (res, child, ticket)
}

} // verus!
