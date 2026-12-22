use vstd::{
    arithmetic::{
        div_mod::{lemma_div_non_zero, lemma_fundamental_div_mod},
        mul::{lemma_mul_inequality, lemma_mul_is_commutative},
        power2::pow2,
    },
    prelude::*,
    seq_lib::*,
    set::lemma_set_contains_len,
};
use vstd_extra::{
    arithmetic::lemma_nat_align_down_within_block,
    drop_tracking::*,
    ghost_tree::*,
    ownership::*,
    panic::allowed_to_panic_if,
    prelude::*,
    seq_extra::{forall_seq, lemma_forall_seq_index},
};

use crate::specs::{
    arch::*,
    mm::{
        frame::{
            mapping::{frame_to_index, index_to_meta},
            meta_owners::{MetaSlotStorage, PtLockCell},
            meta_region_owners::MetaRegionOwners,
        },
        page_table::{owners::*, vaddr_range_proofs::*, *},
    },
};

use crate::mm::{
    MAX_USERSPACE_VADDR, Paddr, PagingConstsTrait, PagingLevel, Vaddr,
    frame::{
        Frame,
        meta::{REF_COUNT_MAX, REF_COUNT_UNIQUE, REF_COUNT_UNUSED},
    },
    nr_subpage_per_huge,
    page_prop::PageProperty,
    page_size,
    page_table::*,
};
use core::{marker::PhantomData, ops::Range};

use crate::specs::mm::frame::frame_specs::FrameRawPerms;

verus! {

broadcast use group_ghost_tree_lemmas;

pub tracked struct CursorContinuation<'rcu, C: PageTableConfig> {
    pub entry_own: EntryOwner<C>,
    pub ghost idx: usize,
    pub ghost tree_level: nat,
    pub children: Seq<Option<OwnerSubtree<C>>>,
    pub ghost guard: PageTableGuard<'rcu, C>,
}

impl<'rcu, C: PageTableConfig> CursorContinuation<'rcu, C> {
    pub open spec fn path(self) -> TreePath<NR_ENTRIES> {
        self.entry_own.path
    }

    pub open spec fn child(self) -> OwnerSubtree<C> {
        self.children[self.idx as int]->0
    }

    pub open spec fn take_child(self) -> (OwnerSubtree<C>, Self) {
        let child = self.children[self.idx as int]->0;
        let cont = Self {
            children: self.children.remove(self.idx as int).insert(self.idx as int, None),
            ..self
        };
        (child, cont)
    }

    pub proof fn tracked_take_child(tracked &mut self) -> (tracked res: OwnerSubtree<C>)
        requires
            old(self).inv(),
            old(self).idx < old(self).children.len(),
            old(self).children[old(self).idx as int] is Some,
        ensures
            res == old(self).take_child().0,
            *final(self) == old(self).take_child().1,
            res.inv(),
    {
        let tracked child = self.children.tracked_remove(old(self).idx as int).tracked_unwrap();
        self.children.tracked_insert(old(self).idx as int, None);
        child
    }

    pub open spec fn put_child(self, child: OwnerSubtree<C>) -> Self {
        Self {
            children: self.children.remove(self.idx as int).insert(self.idx as int, Some(child)),
            ..self
        }
    }

    pub proof fn tracked_put_child(tracked &mut self, tracked child: OwnerSubtree<C>)
        requires
            old(self).idx < old(self).children.len(),
            old(self).children[old(self).idx as int] is None,
        ensures
            *final(self) == old(self).put_child(child),
    {
        let _ = self.children.tracked_remove(old(self).idx as int);
        self.children.tracked_insert(old(self).idx as int, Some(child));
    }

    pub proof fn take_put_child(self)
        requires
            self.idx < self.children.len(),
            self.children[self.idx as int] is Some,
        ensures
            self.take_child().1.put_child(self.take_child().0) == self,
    {
        let child = self.take_child().0;
        let cont = self.take_child().1;
        assert(cont.put_child(child).children == self.children);
    }

    /// Taking a child preserves the continuation invariant.
    pub proof fn take_child_preserves_inv(self)
        requires
            self.inv(),
            self.idx < self.children.len(),
            self.children[self.idx as int] is Some,
        ensures
            self.take_child().1.inv(),
    {
    }

    pub open spec fn make_cont(self, idx: usize, guard: PageTableGuard<'rcu, C>) -> (Self, Self) {
        let child = Self {
            entry_own: self.children[self.idx as int]->0.value(),
            tree_level: (self.tree_level + 1) as nat,
            idx: idx,
            children: self.children[self.idx as int]->0.children(),
            guard: guard,
        };
        let cont = Self { children: self.children.update(self.idx as int, None), ..self };
        (child, cont)
    }

    pub proof fn tracked_make_cont(
        tracked &mut self,
        idx: usize,
        guard: PageTableGuard<'rcu, C>,
    ) -> (tracked res: Self)
        requires
            old(self).children[old(self).idx as int] is Some,
            old(self).children.len() == NR_ENTRIES,
            old(self).idx < NR_ENTRIES,
            idx < NR_ENTRIES,
        ensures
            res == old(self).make_cont(idx, guard).0,
            *final(self) == old(self).make_cont(idx, guard).1,
    {
        lemma_update_is_remove_insert(self.children, old(self).idx as int, None);
        let tracked child = self.children.tracked_remove(old(self).idx as int).tracked_unwrap();
        self.children.tracked_insert(old(self).idx as int, None);
        let tracked (entry_own, children) = child.tracked_into_parts();
        Self { entry_own, tree_level: (old(self).tree_level + 1) as nat, idx, children, guard }
    }

    pub open spec fn restore(self, child: Self) -> (Self, PageTableGuard<'rcu, C>) {
        let child_node = OwnerSubtree::new(child.entry_own, child.tree_level, child.children);
        (
            Self { children: self.children.update(self.idx as int, Some(child_node)), ..self },
            child.guard,
        )
    }

    pub proof fn tracked_restore(tracked &mut self, tracked child: Self) -> (guard: PageTableGuard<
        'rcu,
        C,
    >)
        requires
            old(self).idx < old(self).children.len(),
        ensures
            *final(self) == old(self).restore(child).0,
            guard == old(self).restore(child).1,
    {
        let tracked child_node = OwnerSubtree::tracked_new(
            child.entry_own,
            child.tree_level,
            child.children,
        );
        lemma_update_is_remove_insert(self.children, self.idx as int, Some(child_node));
        let _ = self.children.tracked_remove(self.idx as int);
        self.children.tracked_insert(self.idx as int, Some(child_node));
        child.guard
    }

    pub open spec fn new(
        owner_subtree: OwnerSubtree<C>,
        idx: usize,
        guard: PageTableGuard<'rcu, C>,
    ) -> Self {
        Self {
            entry_own: owner_subtree.value(),
            idx: idx,
            tree_level: owner_subtree.level(),
            children: owner_subtree.children(),
            guard: guard,
        }
    }

    pub proof fn tracked_new(
        tracked owner_subtree: OwnerSubtree<C>,
        idx: usize,
        guard: PageTableGuard<'rcu, C>,
    ) -> tracked Self
        returns
            Self::new(owner_subtree, idx, guard),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let ghost tree_level = owner_subtree.level();
        let tracked (entry_own, children) = owner_subtree.tracked_into_parts();
        Self { entry_own, idx, tree_level, children, guard }
    }

    /// Every present child subtree satisfies `f` at its corresponding tree path.
    #[verifier::opaque]
    pub open spec fn map_children(
        self,
        f: spec_fn(EntryOwner<C>, TreePath<NR_ENTRIES>) -> bool,
    ) -> bool {
        forall|i: int|
            #![trigger(self.children[i])]
            0 <= i < self.children.len() ==> self.children[i] is Some
                ==> self.children[i]->0.subtree_satisfies(self.path().push_tail(i), f)
    }

    /// Extracts one child's property without exposing the sibling quantifier.
    pub proof fn lemma_map_children_unroll(
        self,
        f: spec_fn(EntryOwner<C>, TreePath<NR_ENTRIES>) -> bool,
        i: int,
    )
        requires
            self.map_children(f),
            0 <= i < self.children.len(),
            self.children[i] is Some,
        ensures
            self.children[i]->0.subtree_satisfies(self.path().push_tail(i), f),
    {
        reveal(CursorContinuation::map_children);
    }

    // map_children_lift, lemma_map_children_lift_skip_idx, as_subtree_restore
    // have been moved to tree_lemmas.rs.
    pub open spec fn level(self) -> PagingLevel {
        self.entry_own.node().level()
    }

    pub open spec fn inv_children(self) -> bool {
        self.children.all(|child: Option<OwnerSubtree<C>>| child is Some ==> child->0.inv())
    }

    pub proof fn lemma_inv_children_unroll(self, i: int)
        requires
            self.inv_children(),
            0 <= i < self.children.len(),
            self.children[i] is Some,
        ensures
            self.children[i]->0.inv(),
    {
        let pred = |child: Option<OwnerSubtree<C>>| child is Some ==> child.unwrap().inv();
        assert(pred(self.children[i]));
    }

    pub proof fn lemma_inv_children_unroll_all(self)
        requires
            self.inv_children(),
        ensures
            forall|i: int|
                #![auto]
                0 <= i < self.children.len() ==> self.children[i] is Some
                    ==> self.children[i]->0.inv(),
    {
        let pred = |child: Option<OwnerSubtree<C>>| child is Some ==> child.unwrap().inv();
        assert forall|i: int|
            0 <= i < self.children.len()
                && #[trigger] self.children[i] is Some implies self.children[i].unwrap().inv() by {
            self.lemma_inv_children_unroll(i)
        }
    }

    pub open spec fn inv_children_rel_pred(self) -> spec_fn(int, Option<OwnerSubtree<C>>) -> bool {
        |i: int, child: Option<OwnerSubtree<C>>|
            {
                child is Some ==> {
                    &&& child->0.value().is_node() ==> child->0.value().node_permission is Some
                    &&& child->0.value().slot_snapshot() == self.entry_own.node().slot_view@[i]
                    &&& child->0.value().parent_level == self.level()
                    &&& child->0.level() == self.tree_level + 1
                    &&& child->0.value().path.len() == self.entry_own.node().tree_level + 1
                    &&& child->0.value().match_pte(
                        self.entry_own.node().ptes()[i],
                        self.entry_own.node().level(),
                    )
                    &&& child->0.value().path == self.path().push_tail(i)
                }
            }
    }

    pub open spec fn inv_children_rel(self) -> bool {
        forall_seq(self.children, self.inv_children_rel_pred())
    }

    pub open spec fn pt_inv_children_pred() -> spec_fn(int, Option<OwnerSubtree<C>>) -> bool {
        |i: int, child: Option<OwnerSubtree<C>>|
            child is Some ==> PageTableOwner(child->0).pt_inv()
    }

    pub open spec fn pt_inv_children(self) -> bool {
        forall_seq(self.children, Self::pt_inv_children_pred())
    }

    pub proof fn lemma_pt_inv_children_unroll(self, i: int)
        requires
            self.pt_inv_children(),
            0 <= i < self.children.len(),
            self.children[i] is Some,
        ensures
            PageTableOwner(self.children[i]->0).pt_inv(),
    {
    }

    pub proof fn lemma_inv_children_rel_unroll(self, i: int)
        requires
            self.inv_children_rel(),
            0 <= i < self.children.len(),
            self.children[i] is Some,
        ensures
            self.children[i]->0.value().is_node()
                ==> self.children[i]->0.value().node_permission is Some,
            self.children[i]->0.value().slot_snapshot() == self.entry_own.node().slot_view@[i],
            self.children[i]->0.value().parent_level == self.level(),
            self.children[i]->0.level() == self.tree_level + 1,
            self.children[i]->0.value().path.len() == self.entry_own.node().tree_level + 1,
            self.children[i]->0.value().match_pte(
                self.entry_own.node().ptes()[i],
                self.entry_own.node().level(),
            ),
            self.children[i]->0.value().path == self.path().push_tail(i),
    {
    }

    pub open spec fn inv(self) -> bool {
        &&& self.children.len() == NR_ENTRIES
        &&& 0 <= self.idx < NR_ENTRIES
        &&& self.inv_children()
        &&& self.inv_children_rel()
        &&& self.pt_inv_children()
        &&& self.entry_own.is_node()
        &&& self.entry_own.inv()
        &&& self.tree_level > 0 ==> self.entry_own.node_permission is Some
        &&& self.entry_own.node().relate_guard(self.guard)
        &&& self.tree_level == tree_level_for::<C>(self.level())
        &&& self.tree_level < C::NR_LEVELS
        &&& self.path().len() == self.tree_level
    }

    pub open spec fn all_some(self) -> bool {
        forall|i: int| 0 <= i < NR_ENTRIES ==> self.children[i] is Some
    }

    /// The first address this node covers.
    pub open spec fn node_va(self) -> int {
        vaddr_of::<C>(self.path()) as int
    }

    /// The start of `barrier`, clipped to the addresses this node covers.
    pub open spec fn clip_start(self, barrier: Range<Vaddr>) -> int {
        if (barrier.start as int) < self.node_va() {
            self.node_va()
        } else {
            barrier.start as int
        }
    }

    /// The end of `barrier`, clipped to the addresses this node covers.
    pub open spec fn clip_end(self, barrier: Range<Vaddr>) -> int {
        let span = page_size::<C>((self.level() + 1) as PagingLevel) as int;
        if (barrier.end as int) < self.node_va() + span {
            barrier.end as int
        } else {
            self.node_va() + span
        }
    }

    /// Whether slot `j` covers part of `barrier`, in the index-range form
    /// that `dfs_acquire_lock` iterates over.
    pub open spec fn slot_in_range(self, barrier: Range<Vaddr>, j: int) -> bool {
        let ps = page_size::<C>(self.level()) as int;
        &&& 0 <= j < NR_ENTRIES
        &&& (self.clip_start(barrier) - self.node_va()) / ps <= j < crate::mm::page_table::locking::ceil_div(
            self.clip_end(barrier) - self.node_va(),
            ps,
        )
    }

    /// The part of the cursor's range below this node is all here: every slot
    /// that covers part of `barrier` is present -- except the slot at `idx`
    /// when `hole`, which the cursor has descended into -- and its subtree is
    /// complete on its part of the range.
    ///
    /// Slots outside `barrier` may be absent: they are not the cursor's.
    pub open spec fn complete_in(self, barrier: Range<Vaddr>, hole: bool) -> bool {
        let ps = page_size::<C>(self.level()) as int;
        let s = self.clip_start(barrier);
        let e = self.clip_end(barrier);
        forall|j: int|
            #![trigger self.children[j]]
            self.slot_in_range(barrier, j) && !(hole && j == self.idx) ==> {
                let cva = self.node_va() + j * ps;
                &&& self.children[j] is Some
                &&& crate::mm::page_table::locking::pt_complete_in_range(
                    self.children[j]->0,
                    cva,
                    if s < cva {
                        cva
                    } else {
                        s
                    },
                    if e < cva + ps {
                        e
                    } else {
                        cva + ps
                    },
                    (INC_LEVELS - self.tree_level - 1) as nat,
                )
            }
    }

    /// Descending into the node at `idx`: the child continuation holds all of
    /// the range below it, because the range clipped to the child is the
    /// parent's range clipped again; the parent, now with a hole at `idx`,
    /// keeps the rest.
    pub proof fn lemma_make_cont_complete_in(
        self,
        barrier: Range<Vaddr>,
        idx: usize,
        guard: PageTableGuard<'rcu, C>,
    )
        requires
            self.inv(),
            self.complete_in(barrier, false),
            self.slot_in_range(barrier, self.idx as int),
            self.children[self.idx as int] is Some,
            self.children[self.idx as int]->0.value().is_node(),
            self.children[self.idx as int]->0.value().node().level() + 1 == self.level(),
        ensures
            self.make_cont(idx, guard).0.complete_in(barrier, false),
            self.make_cont(idx, guard).1.complete_in(barrier, true),
    {
        use vstd::arithmetic::mul::*;
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let (child, rest) = self.make_cont(idx, guard);
        let i0 = self.idx as int;
        let t = self.children[i0]->0;
        let path = self.path();
        let ps = page_size::<C>(self.level()) as int;
        let span = page_size::<C>((self.level() + 1) as PagingLevel) as int;
        let node_va = self.node_va();
        let s = self.clip_start(barrier);
        let e = self.clip_end(barrier);
        let depth = (INC_LEVELS - self.tree_level - 1) as nat;
        self.lemma_inv_children_rel_unroll(i0);
        // The child's addresses start `idx` slots into the node.
        path.lemma_push_tail_preserves_inv(i0);
        PageTableOwner::<C>::lemma_vaddr_push_tail_eq(path, i0);
        lemma_vaddr_of_eq_int::<C>(path);
        lemma_vaddr_of_eq_int::<C>(path.push_tail(i0));
        let cva = node_va + i0 * ps;
        assert(child.path() == path.push_tail(i0));
        assert(child.node_va() == cva);
        crate::specs::mm::page_table::cursor::page_size_lemmas::lemma_page_size_next::<C>(
            self.level(),
        );
        crate::arch::mm::lemma_nr_subpage_per_huge_eq_nr_entries();
        assert(span == NR_ENTRIES * ps);
        assert(i0 * ps + ps <= NR_ENTRIES * ps) by {
            lemma_mul_is_distributive_add_other_way(ps, i0, 1);
            lemma_mul_inequality(i0 + 1, NR_ENTRIES as int, ps);
        }
        assert(0 <= i0 * ps) by {
            lemma_mul_nonnegative(i0, ps);
        }
        // Clipping to the child is clipping the parent's clip again.
        assert(child.level() + 1 == self.level());
        let s1 = if s < cva {
            cva
        } else {
            s
        };
        let e1 = if e < cva + ps {
            e
        } else {
            cva + ps
        };
        assert(child.clip_start(barrier) == s1);
        assert(child.clip_end(barrier) == e1);
        // The parent's completeness at `idx`, unfolded one level.
        assert(crate::mm::page_table::locking::pt_complete_in_range(t, cva, s1, e1, depth));
        assert(depth > 0);
        let cps = page_size::<C>(child.level()) as int;
        assert forall|j: int|
            #![trigger child.children[j]]
            child.slot_in_range(barrier, j) && !(false && j == child.idx) implies {
            let ccva = child.node_va() + j * cps;
            &&& child.children[j] is Some
            &&& crate::mm::page_table::locking::pt_complete_in_range(
                child.children[j]->0,
                ccva,
                if child.clip_start(barrier) < ccva {
                    ccva
                } else {
                    child.clip_start(barrier)
                },
                if child.clip_end(barrier) < ccva + cps {
                    child.clip_end(barrier)
                } else {
                    ccva + cps
                },
                (INC_LEVELS - child.tree_level - 1) as nat,
            )
        } by {
            assert(t.has_child(j));
        }
        assert forall|j: int|
            #![trigger rest.children[j]]
            rest.slot_in_range(barrier, j) && !(true && j == rest.idx) implies {
            let jcva = rest.node_va() + j * ps;
            &&& rest.children[j] is Some
            &&& crate::mm::page_table::locking::pt_complete_in_range(
                rest.children[j]->0,
                jcva,
                if rest.clip_start(barrier) < jcva {
                    jcva
                } else {
                    rest.clip_start(barrier)
                },
                if rest.clip_end(barrier) < jcva + ps {
                    rest.clip_end(barrier)
                } else {
                    jcva + ps
                },
                (INC_LEVELS - rest.tree_level - 1) as nat,
            )
        } by {
            assert(rest.children[j] == self.children[j]);
            assert(self.slot_in_range(barrier, j));
        }
    }

    /// The converse of [`Self::lemma_make_cont_complete_in`]: putting a child
    /// continuation that holds all of the range below it back into the hole
    /// at `idx` gives a parent that holds all of its range.
    pub proof fn lemma_restore_complete_in(self, child: Self, barrier: Range<Vaddr>)
        requires
            self.inv(),
            child.inv(),
            self.complete_in(barrier, true),
            child.complete_in(barrier, false),
            child.path() == self.path().push_tail(self.idx as int),
            child.level() + 1 == self.level(),
            child.tree_level == self.tree_level + 1,
        ensures
            self.restore(child).0.complete_in(barrier, false),
    {
        use vstd::arithmetic::mul::*;
        broadcast use group_ghost_tree_lemmas;
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let res = self.restore(child).0;
        let i0 = self.idx as int;
        let t = OwnerSubtree::new(child.entry_own, child.tree_level, child.children);
        let path = self.path();
        let ps = page_size::<C>(self.level()) as int;
        let span = page_size::<C>((self.level() + 1) as PagingLevel) as int;
        let node_va = self.node_va();
        let s = self.clip_start(barrier);
        let e = self.clip_end(barrier);
        let depth = (INC_LEVELS - self.tree_level - 1) as nat;
        path.lemma_push_tail_preserves_inv(i0);
        PageTableOwner::<C>::lemma_vaddr_push_tail_eq(path, i0);
        lemma_vaddr_of_eq_int::<C>(path);
        lemma_vaddr_of_eq_int::<C>(path.push_tail(i0));
        let cva = node_va + i0 * ps;
        assert(child.node_va() == cva);
        crate::specs::mm::page_table::cursor::page_size_lemmas::lemma_page_size_next::<C>(
            self.level(),
        );
        crate::arch::mm::lemma_nr_subpage_per_huge_eq_nr_entries();
        assert(span == NR_ENTRIES * ps);
        assert(i0 * ps + ps <= NR_ENTRIES * ps) by {
            lemma_mul_is_distributive_add_other_way(ps, i0, 1);
            lemma_mul_inequality(i0 + 1, NR_ENTRIES as int, ps);
        }
        assert(0 <= i0 * ps) by {
            lemma_mul_nonnegative(i0, ps);
        }
        let s1 = if s < cva {
            cva
        } else {
            s
        };
        let e1 = if e < cva + ps {
            e
        } else {
            cva + ps
        };
        assert(child.clip_start(barrier) == s1);
        assert(child.clip_end(barrier) == e1);
        assert(t.value() == child.entry_own);
        assert(t.children() == child.children);
        let cps = page_size::<C>(child.level()) as int;
        // The restored child is complete on its part of the range.
        assert(depth > 0);
        assert(crate::mm::page_table::locking::pt_complete_in_range(t, cva, s1, e1, depth)) by {
            assert forall|j: int|
                #![trigger t.has_child(j)]
                0 <= j < NR_ENTRIES && (s1 - cva) / cps <= j < crate::mm::page_table::locking::ceil_div(
                    e1 - cva,
                    cps,
                ) implies {
                let ccva = cva + j * cps;
                &&& t.has_child(j)
                &&& crate::mm::page_table::locking::pt_complete_in_range(
                    t.child(j),
                    ccva,
                    if s1 < ccva {
                        ccva
                    } else {
                        s1
                    },
                    if e1 < ccva + cps {
                        e1
                    } else {
                        ccva + cps
                    },
                    (depth - 1) as nat,
                )
            } by {
                assert(child.slot_in_range(barrier, j));
                assert(child.children[j] is Some);
            }
        }
        assert forall|j: int|
            #![trigger res.children[j]]
            res.slot_in_range(barrier, j) && !(false && j == res.idx) implies {
            let jcva = res.node_va() + j * ps;
            &&& res.children[j] is Some
            &&& crate::mm::page_table::locking::pt_complete_in_range(
                res.children[j]->0,
                jcva,
                if res.clip_start(barrier) < jcva {
                    jcva
                } else {
                    res.clip_start(barrier)
                },
                if res.clip_end(barrier) < jcva + ps {
                    res.clip_end(barrier)
                } else {
                    jcva + ps
                },
                (INC_LEVELS - res.tree_level - 1) as nat,
            )
        } by {
            if j != i0 {
                assert(res.children[j] == self.children[j]);
                assert(self.slot_in_range(barrier, j));
            }
        }
    }

    /// Replacing the child at `idx` with a complete subtree keeps the node
    /// complete over `barrier`.
    pub proof fn lemma_complete_in_replace_child(self, old: Self, barrier: Range<Vaddr>)
        requires
            old.complete_in(barrier, false),
            self.path() == old.path(),
            self.level() == old.level(),
            self.tree_level == old.tree_level,
            self.idx == old.idx,
            forall|j: int|
                0 <= j < NR_ENTRIES && j != self.idx ==> #[trigger] self.children[j]
                    == old.children[j],
            self.children[self.idx as int] is Some,
            PageTableOwner(self.children[self.idx as int]->0).pt_complete_at(
                (INC_LEVELS - self.tree_level - 1) as nat,
            ),
        ensures
            self.complete_in(barrier, false),
    {
        let ps = page_size::<C>(self.level()) as int;
        let s = self.clip_start(barrier);
        let e = self.clip_end(barrier);
        assert forall|j: int|
            #![trigger self.children[j]]
            self.slot_in_range(barrier, j) implies {
            let cva = self.node_va() + j * ps;
            &&& self.children[j] is Some
            &&& crate::mm::page_table::locking::pt_complete_in_range(
                self.children[j]->0,
                cva,
                if s < cva {
                    cva
                } else {
                    s
                },
                if e < cva + ps {
                    e
                } else {
                    cva + ps
                },
                (INC_LEVELS - self.tree_level - 1) as nat,
            )
        } by {
            let cva = self.node_va() + j * ps;
            if j == self.idx {
                crate::mm::page_table::locking::lemma_pt_complete_in_range_from_complete(
                    self.children[j]->0,
                    cva,
                    if s < cva {
                        cva
                    } else {
                        s
                    },
                    if e < cva + ps {
                        e
                    } else {
                        cva + ps
                    },
                    (INC_LEVELS - self.tree_level - 1) as nat,
                );
            } else {
                assert(self.children[j] == old.children[j]);
                assert(old.slot_in_range(barrier, j));
            }
        }
    }

    /// Of the nodes below this one, the continuation holds only those in
    /// `barrier` ([`pt_nodes_in_range`]): a slot outside it holds at most a
    /// non-node entry.
    ///
    /// [`pt_nodes_in_range`]: crate::mm::page_table::locking::pt_nodes_in_range
    pub open spec fn nodes_in(self, barrier: Range<Vaddr>) -> bool {
        let ps = page_size::<C>(self.level()) as int;
        let s = self.clip_start(barrier);
        let e = self.clip_end(barrier);
        forall|j: int|
            #![trigger self.children[j]]
            0 <= j < NR_ENTRIES && self.children[j] is Some ==> if self.slot_in_range(barrier, j) {
                let cva = self.node_va() + j * ps;
                crate::mm::page_table::locking::pt_nodes_in_range(
                    self.children[j]->0,
                    cva,
                    if s < cva {
                        cva
                    } else {
                        s
                    },
                    if e < cva + ps {
                        e
                    } else {
                        cva + ps
                    },
                    (INC_LEVELS - self.tree_level - 1) as nat,
                )
            } else {
                !self.children[j]->0.value().is_node()
            }
    }

    /// Descending into the node at `idx` keeps only the nodes in `barrier`,
    /// in the child continuation and in the parent.
    pub proof fn lemma_make_cont_nodes_in(
        self,
        barrier: Range<Vaddr>,
        idx: usize,
        guard: PageTableGuard<'rcu, C>,
    )
        requires
            self.inv(),
            self.nodes_in(barrier),
            self.slot_in_range(barrier, self.idx as int),
            self.children[self.idx as int] is Some,
            self.children[self.idx as int]->0.value().is_node(),
            self.children[self.idx as int]->0.value().node().level() + 1 == self.level(),
        ensures
            self.make_cont(idx, guard).0.nodes_in(barrier),
            self.make_cont(idx, guard).1.nodes_in(barrier),
    {
        use vstd::arithmetic::mul::*;
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let (child, rest) = self.make_cont(idx, guard);
        let i0 = self.idx as int;
        let t = self.children[i0]->0;
        let path = self.path();
        let ps = page_size::<C>(self.level()) as int;
        let span = page_size::<C>((self.level() + 1) as PagingLevel) as int;
        let node_va = self.node_va();
        let s = self.clip_start(barrier);
        let e = self.clip_end(barrier);
        let depth = (INC_LEVELS - self.tree_level - 1) as nat;
        self.lemma_inv_children_rel_unroll(i0);
        path.lemma_push_tail_preserves_inv(i0);
        PageTableOwner::<C>::lemma_vaddr_push_tail_eq(path, i0);
        lemma_vaddr_of_eq_int::<C>(path);
        lemma_vaddr_of_eq_int::<C>(path.push_tail(i0));
        let cva = node_va + i0 * ps;
        assert(child.path() == path.push_tail(i0));
        assert(child.node_va() == cva);
        crate::specs::mm::page_table::cursor::page_size_lemmas::lemma_page_size_next::<C>(
            self.level(),
        );
        crate::arch::mm::lemma_nr_subpage_per_huge_eq_nr_entries();
        assert(span == NR_ENTRIES * ps);
        assert(i0 * ps + ps <= NR_ENTRIES * ps) by {
            lemma_mul_is_distributive_add_other_way(ps, i0, 1);
            lemma_mul_inequality(i0 + 1, NR_ENTRIES as int, ps);
        }
        assert(0 <= i0 * ps) by {
            lemma_mul_nonnegative(i0, ps);
        }
        assert(child.level() + 1 == self.level());
        let s1 = if s < cva {
            cva
        } else {
            s
        };
        let e1 = if e < cva + ps {
            e
        } else {
            cva + ps
        };
        assert(child.clip_start(barrier) == s1);
        assert(child.clip_end(barrier) == e1);
        assert(crate::mm::page_table::locking::pt_nodes_in_range(t, cva, s1, e1, depth));
        assert(depth > 0);
        let cps = page_size::<C>(child.level()) as int;
        assert forall|j: int|
            #![trigger child.children[j]]
            0 <= j < NR_ENTRIES && child.children[j] is Some implies if child.slot_in_range(
                barrier,
                j,
            ) {
                let ccva = child.node_va() + j * cps;
                crate::mm::page_table::locking::pt_nodes_in_range(
                    child.children[j]->0,
                    ccva,
                    if child.clip_start(barrier) < ccva {
                        ccva
                    } else {
                        child.clip_start(barrier)
                    },
                    if child.clip_end(barrier) < ccva + cps {
                        child.clip_end(barrier)
                    } else {
                        ccva + cps
                    },
                    (INC_LEVELS - child.tree_level - 1) as nat,
                )
            } else {
                !child.children[j]->0.value().is_node()
            } by {
            assert(t.has_child(j));
        }
        assert forall|j: int|
            #![trigger rest.children[j]]
            0 <= j < NR_ENTRIES && rest.children[j] is Some implies if rest.slot_in_range(
                barrier,
                j,
            ) {
                let jcva = rest.node_va() + j * ps;
                crate::mm::page_table::locking::pt_nodes_in_range(
                    rest.children[j]->0,
                    jcva,
                    if rest.clip_start(barrier) < jcva {
                        jcva
                    } else {
                        rest.clip_start(barrier)
                    },
                    if rest.clip_end(barrier) < jcva + ps {
                        rest.clip_end(barrier)
                    } else {
                        jcva + ps
                    },
                    (INC_LEVELS - rest.tree_level - 1) as nat,
                )
            } else {
                !rest.children[j]->0.value().is_node()
            } by {
            assert(rest.children[j] == self.children[j]);
        }
    }

    /// The converse of [`Self::lemma_make_cont_nodes_in`]: putting a child
    /// continuation back into the hole at `idx`, in `barrier`.
    pub proof fn lemma_restore_nodes_in(self, child: Self, barrier: Range<Vaddr>)
        requires
            self.inv(),
            child.inv(),
            self.nodes_in(barrier),
            child.nodes_in(barrier),
            self.slot_in_range(barrier, self.idx as int),
            child.path() == self.path().push_tail(self.idx as int),
            child.level() + 1 == self.level(),
            child.tree_level == self.tree_level + 1,
        ensures
            self.restore(child).0.nodes_in(barrier),
    {
        use vstd::arithmetic::mul::*;
        broadcast use group_ghost_tree_lemmas;
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let res = self.restore(child).0;
        let i0 = self.idx as int;
        let t = OwnerSubtree::new(child.entry_own, child.tree_level, child.children);
        let path = self.path();
        let ps = page_size::<C>(self.level()) as int;
        let span = page_size::<C>((self.level() + 1) as PagingLevel) as int;
        let node_va = self.node_va();
        let s = self.clip_start(barrier);
        let e = self.clip_end(barrier);
        let depth = (INC_LEVELS - self.tree_level - 1) as nat;
        path.lemma_push_tail_preserves_inv(i0);
        PageTableOwner::<C>::lemma_vaddr_push_tail_eq(path, i0);
        lemma_vaddr_of_eq_int::<C>(path);
        lemma_vaddr_of_eq_int::<C>(path.push_tail(i0));
        let cva = node_va + i0 * ps;
        assert(child.node_va() == cva);
        crate::specs::mm::page_table::cursor::page_size_lemmas::lemma_page_size_next::<C>(
            self.level(),
        );
        crate::arch::mm::lemma_nr_subpage_per_huge_eq_nr_entries();
        assert(span == NR_ENTRIES * ps);
        assert(i0 * ps + ps <= NR_ENTRIES * ps) by {
            lemma_mul_is_distributive_add_other_way(ps, i0, 1);
            lemma_mul_inequality(i0 + 1, NR_ENTRIES as int, ps);
        }
        assert(0 <= i0 * ps) by {
            lemma_mul_nonnegative(i0, ps);
        }
        let s1 = if s < cva {
            cva
        } else {
            s
        };
        let e1 = if e < cva + ps {
            e
        } else {
            cva + ps
        };
        assert(child.clip_start(barrier) == s1);
        assert(child.clip_end(barrier) == e1);
        assert(t.value() == child.entry_own);
        assert(t.children() == child.children);
        let cps = page_size::<C>(child.level()) as int;
        assert(depth > 0);
        assert(crate::mm::page_table::locking::pt_nodes_in_range(t, cva, s1, e1, depth)) by {
            assert forall|j: int|
                #![trigger t.has_child(j)]
                0 <= j < NR_ENTRIES && t.has_child(j) implies if (s1 - cva) / cps <= j
                    < crate::mm::page_table::locking::ceil_div(e1 - cva, cps) {
                    let ccva = cva + j * cps;
                    crate::mm::page_table::locking::pt_nodes_in_range(
                        t.child(j),
                        ccva,
                        if s1 < ccva {
                            ccva
                        } else {
                            s1
                        },
                        if e1 < ccva + cps {
                            e1
                        } else {
                            ccva + cps
                        },
                        (depth - 1) as nat,
                    )
                } else {
                    !t.child(j).value().is_node()
                } by {
                assert(child.children[j] is Some);
            }
        }
        assert forall|j: int|
            #![trigger res.children[j]]
            0 <= j < NR_ENTRIES && res.children[j] is Some implies if res.slot_in_range(barrier, j) {
                let jcva = res.node_va() + j * ps;
                crate::mm::page_table::locking::pt_nodes_in_range(
                    res.children[j]->0,
                    jcva,
                    if res.clip_start(barrier) < jcva {
                        jcva
                    } else {
                        res.clip_start(barrier)
                    },
                    if res.clip_end(barrier) < jcva + ps {
                        res.clip_end(barrier)
                    } else {
                        jcva + ps
                    },
                    (INC_LEVELS - res.tree_level - 1) as nat,
                )
            } else {
                !res.children[j]->0.value().is_node()
            } by {
            if j != i0 {
                assert(res.children[j] == self.children[j]);
            }
        }
    }

    /// Replacing the child at `idx`, a slot in `barrier`, with a flat
    /// subtree keeps only the nodes in `barrier`.
    pub proof fn lemma_nodes_in_replace_child(self, old: Self, barrier: Range<Vaddr>)
        requires
            old.nodes_in(barrier),
            self.path() == old.path(),
            self.level() == old.level(),
            self.tree_level == old.tree_level,
            self.idx == old.idx,
            self.slot_in_range(barrier, self.idx as int),
            forall|j: int|
                0 <= j < NR_ENTRIES && j != self.idx ==> #[trigger] self.children[j]
                    == old.children[j],
            self.children[self.idx as int] is Some ==> crate::mm::page_table::locking::pt_flat(
                self.children[self.idx as int]->0,
            ),
        ensures
            self.nodes_in(barrier),
    {
        let ps = page_size::<C>(self.level()) as int;
        let s = self.clip_start(barrier);
        let e = self.clip_end(barrier);
        assert forall|j: int|
            #![trigger self.children[j]]
            0 <= j < NR_ENTRIES && self.children[j] is Some implies if self.slot_in_range(
                barrier,
                j,
            ) {
                let cva = self.node_va() + j * ps;
                crate::mm::page_table::locking::pt_nodes_in_range(
                    self.children[j]->0,
                    cva,
                    if s < cva {
                        cva
                    } else {
                        s
                    },
                    if e < cva + ps {
                        e
                    } else {
                        cva + ps
                    },
                    (INC_LEVELS - self.tree_level - 1) as nat,
                )
            } else {
                !self.children[j]->0.value().is_node()
            } by {
            let cva = self.node_va() + j * ps;
            if j == self.idx {
                crate::mm::page_table::locking::lemma_pt_nodes_in_range_flat(
                    self.children[j]->0,
                    cva,
                    if s < cva {
                        cva
                    } else {
                        s
                    },
                    if e < cva + ps {
                        e
                    } else {
                        cva + ps
                    },
                    (INC_LEVELS - self.tree_level - 1) as nat,
                );
            } else {
                assert(self.children[j] == old.children[j]);
            }
        }
    }

    pub open spec fn all_but_index_some(self) -> bool {
        &&& forall|i: int| 0 <= i < self.idx ==> self.children[i] is Some
        &&& forall|i: int| self.idx < i < NR_ENTRIES ==> self.children[i] is Some
        &&& self.children[self.idx as int] is None
    }

    pub open spec fn inc_index(self) -> Self {
        Self { idx: (self.idx + 1) as usize, ..self }
    }

    pub proof fn do_inc_index(tracked &mut self)
        requires
            old(self).idx + 1 < NR_ENTRIES,
        ensures
            *final(self) == old(self).inc_index(),
    {
        self.idx = (self.idx + 1) as usize;
    }

    /// The cursor holds this node's lock: its guard is recorded in `guards`,
    /// and so is its lock cell (which the cursor keeps in
    /// [`CursorOwner::cells`]).
    pub open spec fn node_locked(self, guards: Guards) -> bool {
        &&& guards.lock_held(self.guard.inner.slot_vaddr())
        &&& self.entry_own.node().held_in(guards)
    }

    pub open spec fn view_mappings(self) -> Set<Mapping> {
        self.children.map(
            |i, child: Option<OwnerSubtree<C>>|
                if child is Some {
                    PageTableOwner(child->0).view_rec(self.path().push_tail(i))
                } else {
                    Set::empty()
                },
        ).to_set().flatten()
    }

    pub broadcast proof fn lemma_view_mappings_contains(self)
        ensures
            #![trigger self.view_mappings()]
            forall|m: Mapping| #[trigger]
                self.view_mappings().contains(m) ==> exists|i: int|
                    #![trigger self.children[i]]
                    0 <= i < self.children.len() && self.children[i] is Some && PageTableOwner(
                        self.children[i]->0,
                    ).view_rec(self.path().push_tail(i)).contains(m),
    {
        broadcast use vstd::seq_lib::group_seq_properties;

    }

    pub broadcast proof fn lemma_view_mappings_intro(self, m: Mapping, i: int)
        requires
            0 <= i < self.children.len(),
            self.children[i] is Some,
            #[trigger] PageTableOwner(self.children[i]->0).view_rec(
                self.path().push_tail(i),
            ).contains(m),
        ensures
            self.view_mappings().contains(m),
    {
        broadcast use vstd::seq_lib::group_seq_properties;

        let mapped = self.children.map(
            |i, child: Option<OwnerSubtree<C>>|
                if child is Some {
                    PageTableOwner(child->0).view_rec(self.path().push_tail(i))
                } else {
                    Set::empty()
                },
        );
        assert(mapped.to_set().contains(mapped[i]));
    }

    pub open spec fn as_subtree(self) -> OwnerSubtree<C> {
        OwnerSubtree::new(self.entry_own, self.tree_level, self.children)
    }

    pub open spec fn as_page_table_owner(self) -> PageTableOwner<C> {
        PageTableOwner(self.as_subtree())
    }

    pub open spec fn view_mappings_take_child_spec(self) -> Set<Mapping> {
        PageTableOwner(self.children[self.idx as int]->0).view_rec(
            self.path().push_tail(self.idx as int),
        )
    }

    /// Proves `rel_children` for a child that was taken from the continuation, modified
    /// (by protect, alloc_if_none, or split_if_mapped_huge), and placed back at the same index.
    ///
    /// The key inputs are:
    /// - `node_matching` from the operation's postcondition (provides `match_pte`)
    /// - The child's path and path length (preserved by the operation)
    /// - The entry's path (unchanged through the reconstruction)
    /// Proves `rel_children` from `node_matching`. After taking a child from a continuation,
    /// modifying it (protect/alloc/split), and restoring `entry_own.node = Some(parent_owner)`,
    /// `rel_children` holds for any `entry_own` that has `node == Some(parent_owner)` and the
    /// correct `path`.
    pub proof fn lemma_rel_children_from_node_matching(
        entry: &Entry<'_, 'rcu, C>,
        child_value: EntryOwner<C>,
        parent_owner: NodeOwner<C>,
        guard: PageTableGuard<'rcu, C>,
        entry_own: EntryOwner<C>,
        idx: usize,
    )
        requires
            entry.node_matching(child_value, parent_owner, guard),
            entry.idx == idx,
            entry_own.is_node(),
            entry_own.node() == parent_owner,
            child_value.path == entry_own.path.push_tail(idx as int),
            child_value.path.len() == parent_owner.tree_level + 1,
        ensures
            child_value.is_node() ==> child_value.node_permission is Some,
            child_value.slot_snapshot() == parent_owner.slot_view@[idx as int],
            child_value.path.len() == parent_owner.tree_level + 1,
            child_value.match_pte(parent_owner.ptes()[idx as int], parent_owner.level()),
            child_value.path == entry_own.path.push_tail(idx as int),
            child_value.parent_level == parent_owner.level(),
    {
    }

    /// After restoring `entry_own.node = Some(parent_owner)` and putting the child back
    /// at `idx`, the continuation invariant holds.
    ///
    /// Caller passes the pre-modification continuation `cont_old` and its
    /// parent_owner `parent_old` so we can recover the per-`j != idx`
    /// `inv_children_rel`/`pt_inv_children` facts from `cont_old.inv()`.
    /// Operations that take/restore (alloc_if_none, split_if_mapped_huge,
    /// protect, replace) all preserve the parent's other PTEs and the
    /// children at `j != idx`.
    pub proof fn lemma_continuation_inv_holds_after_child_restore(
        self,
        cont_old: Self,
        parent_old: NodeOwner<C>,
    )
        requires
    // Old continuation was inv with parent_old wired in

            cont_old.inv(),
            cont_old.entry_own.is_node(),
            cont_old.entry_own.node() == parent_old,
            // Frozen fields shared with cont_old
            self.children.len() == cont_old.children.len(),
            self.idx == cont_old.idx,
            self.tree_level == cont_old.tree_level,
            self.guard == cont_old.guard,
            // entry_own changed only by the Node payload and otherwise keeps
            // the surrounding owner metadata.
            self.entry_own.is_absent() == cont_old.entry_own.is_absent(),
            self.entry_own.path == cont_old.entry_own.path,
            self.entry_own.parent_level == cont_old.entry_own.parent_level,
            self.entry_own.node_permission == cont_old.entry_own.node_permission,
            // entry_own's new parent is well-formed and structurally matches the old
            self.entry_own.is_node(),
            self.entry_own.inv(),
            self.entry_own.node().relate_guard(self.guard),
            self.entry_own.node().level() == parent_old.level(),
            self.entry_own.node().tree_level == parent_old.tree_level,
            // Other PTEs preserved (operation only touched the entry at idx)
            forall|j: int|
                0 <= j < NR_ENTRIES && j != self.idx ==> #[trigger] self.entry_own.node().ptes()[j]
                    == parent_old.ptes()[j],
            forall|j: int|
                0 <= j < NR_ENTRIES && j != self.idx
                    ==> #[trigger] self.entry_own.node().slot_view@[j] == parent_old.slot_view@[j],
            // Children at j != idx untouched
            forall|j: int|
                0 <= j < NR_ENTRIES && j != self.idx ==> #[trigger] self.children[j]
                    == cont_old.children[j],
            // Standard size/index facts (also implied by cont_old.inv()
            // + frozen fields, but stated directly to avoid extra unrolls).
            self.children.len() == NR_ENTRIES,
            0 <= self.idx < NR_ENTRIES,
            self.tree_level == tree_level_for::<C>(self.level()),
            self.tree_level < C::NR_LEVELS,
            self.path().len() == self.tree_level,
            // The new child at idx is well-formed
            self.children[self.idx as int] is Some,
            self.children[self.idx as int]->0.inv(),
            self.children[self.idx as int]->0.value().is_node()
                ==> self.children[self.idx as int]->0.value().node_permission is Some,
            self.children[self.idx as int]->0.value().slot_snapshot()
                == self.entry_own.node().slot_view@[self.idx as int],
            self.children[self.idx as int]->0.value().parent_level == self.level(),
            self.children[self.idx as int]->0.value().path == self.path().push_tail(
                self.idx as int,
            ),
            self.children[self.idx as int]->0.level() == self.tree_level + 1,
            self.children[self.idx as int]->0.value().path.len() == self.entry_own.node().tree_level
                + 1,
            self.children[self.idx as int]->0.value().match_pte(
                self.entry_own.node().ptes()[self.idx as int],
                self.entry_own.node().level(),
            ),
            // The new child satisfies the PT-specific tree invariant. This is
            // operation-specific (alloc_if_none/protect/split_if_mapped_huge/
            // replace each establish it differently) so it's lifted to a
            // precondition rather than discharged here.
            PageTableOwner(self.children[self.idx as int]->0).pt_inv(),
            PageTableOwner(self.children[self.idx as int]->0).pt_complete(),
        ensures
            self.inv(),
    {
    }

    pub proof fn tracked_new_child(
        tracked &self,
        paddr: Paddr,
        prop: PageProperty,
        permission: Option<FrameRawPerms>,
        tracked regions: &mut MetaRegionOwners,
    ) -> (tracked res: OwnerSubtree<C>)
        requires
            self.inv(),
            self.level() <= C::NR_LEVELS,
            old(regions).slots.contains_key(frame_to_index(paddr)),
            valid_frame_paddr(paddr),
            paddr % page_size::<C>(self.level()) == 0,
            paddr + page_size::<C>(self.level()) <= MAX_PADDR,
            C::raw_item_well_formed((paddr, self.level(), prop, Tracked(permission))),
            C::E::new_page_req(paddr, self.level(), prop),
            self.path().push_tail(self.idx as int).inv(),
        ensures
            final(regions).slot_owners == old(regions).slot_owners,
            final(regions).slots == old(regions).slots,
            final(regions).parentage == old(regions).parentage,
            // Allocating a child doesn't touch the segment obligation ledger.
            res.value() == EntryOwner::<C>::new_frame(
                paddr,
                self.path().push_tail(self.idx as int),
                self.level(),
                prop,
                permission,
            ),
            res.inv(),
            res.level() == self.tree_level + 1,
            res == OwnerSubtree::new_val(res.value(), res.level() as nat),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let tracked mut owner = EntryOwner::<C>::tracked_new_frame(
            paddr,
            self.path().push_tail(self.idx as int),
            self.level(),
            prop,
            permission,
        );
        OwnerSubtree::tracked_new_val(owner, self.tree_level + 1)
    }

    pub broadcast group group_lemmas {
        CursorContinuation::lemma_view_mappings_contains,
        CursorContinuation::lemma_view_mappings_intro,
    }
}

/// No node in the subtree has a live guard.
pub open spec fn node_unguarded<C: PageTableConfig>(guards: Guards) -> spec_fn(
    EntryOwner<C>,
    TreePath<NR_ENTRIES>,
) -> bool {
    |e: EntryOwner<C>, p: TreePath<NR_ENTRIES>|
        e.is_node() ==> {
            &&& guards.unlocked(e.node().slot_vaddr())
            &&& !guards.held.contains_key(e.node().slot_vaddr())
        }
}

/// No node strictly below the root of `t` has a live guard.
pub open spec fn children_unguarded<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    guards: Guards,
) -> bool {
    forall|i: int|
        0 <= i < NR_ENTRIES && #[trigger] t.has_child(i) ==> t.child(i).subtree_satisfies(
            t.value().path.push_tail(i),
            node_unguarded::<C>(guards),
        )
}

pub tracked struct CursorOwner<'rcu, C: PageTableConfig> {
    pub ghost level: PagingLevel,
    pub continuations: Map<int, CursorContinuation<'rcu, C>>,
    /// The lock cells of the nodes the cursor has locked, by node address.
    /// They are recorded in `Guards::held` ([`Guards::cells_wf`]); the page
    /// table tree in `continuations` does not hold them.
    pub cells: Map<usize, PtLockCell>,
    pub ghost va: Vaddr,
    pub ghost barrier_va: Range<Vaddr>,
    pub ghost guard_level: PagingLevel,
    pub ghost prefix: Vaddr,
}

impl<'rcu, C: PageTableConfig> Inv for CursorOwner<'rcu, C> {
    open spec fn inv(self) -> bool {
        &&& self.va % C::BASE_PAGE_SIZE == 0
        &&& 1 <= self.level <= C::NR_LEVELS
        &&& 1 <= self.guard_level
            <= C::NR_LEVELS
        // A terminal cursor may equal the managed range's exclusive end.
        &&& page_table_managed_start_spec::<C>() <= self.va <= page_table_managed_end_spec::<C>()
        &&& self.locked_range().start <= self.barrier_va.start < self.barrier_va.end
            <= self.locked_range().end
        &&& self.barrier_va.start % C::BASE_PAGE_SIZE == 0
        &&& self.barrier_va.end % C::BASE_PAGE_SIZE == 0
        &&& is_valid_range_spec::<C>(self.barrier_va)
        &&& self.barrier_va.end + page_size::<C>(self.guard_level)
            <= page_table_coverage_end_spec::<
            C,
        >()
        // The cursor never ascends above its guard node.
        &&& self.level <= self.guard_level
        // The cursor holds the nodes from its guard node down to its current
        // node, and all of its range below them: the slots there are present
        // and their subtrees complete on the range. Slots outside the range
        // may be absent. It holds nothing above the guard node.
        // Of the nodes below them, it holds only those that cover part of
        // its range: another cursor may lock the others.
        &&& self.continuations[self.level - 1].complete_in(self.barrier_va, false)
        &&& self.continuations[self.level - 1].nodes_in(self.barrier_va)
        &&& forall|i: int|
            self.level <= i < self.guard_level ==> {
                &&& (#[trigger] self.continuations[i]).children[self.continuations[i].idx as int] is None
                &&& self.continuations[i].slot_in_range(
                    self.barrier_va,
                    self.continuations[i].idx as int,
                )
                &&& self.continuations[i].complete_in(self.barrier_va, true)
                &&& self.continuations[i].nodes_in(self.barrier_va)
            }
        &&& forall|i: int| #[trigger]
            self.continuations.contains_key(i) ==> self.level - 1 <= i < self.guard_level
        // The guard node is the node at `prefix`.
        &&& forall|k: int|
            0 <= k < C::NR_LEVELS - self.guard_level ==> #[trigger] self.continuations[self.guard_level
                - 1].path()[k] == pte_index_spec::<C>(self.prefix, (C::NR_LEVELS - k) as PagingLevel)
        // When the guard node is the root, the root's entries outside the
        // configured index range are not the cursor's to use.
        &&& self.guard_level == C::NR_LEVELS && self.level < C::NR_LEVELS ==> {
            &&& C::TOP_LEVEL_INDEX_RANGE.start <= self.continuations[C::NR_LEVELS - 1].idx
                < C::TOP_LEVEL_INDEX_RANGE.end
        }
        &&& self.guard_level == C::NR_LEVELS ==> forall|j: int|
            #![trigger self.continuations[C::NR_LEVELS - 1].children[j]]
            0 <= j < NR_ENTRIES && !(C::TOP_LEVEL_INDEX_RANGE.start <= j
                < C::TOP_LEVEL_INDEX_RANGE.end) ==> {
                self.continuations[C::NR_LEVELS - 1].children[j] matches Some(child) ==> {
                    child.value().is_borrowed() || child.value().is_absent()
                }
            }
        &&& self.prefix % C::BASE_PAGE_SIZE == 0
        &&& self.prefix <= self.va
        &&& forall|i: int|
            1 <= i <= self.guard_level ==> #[trigger] pte_index_spec::<C>(
                self.prefix,
                i as PagingLevel,
            ) == 0
        &&& self.guard_level < C::NR_LEVELS ==> page_table_managed_start_spec::<C>() <= self.prefix
            < page_table_managed_end_spec::<C>()
        &&& vaddr_leading_part_spec::<C>(self.va) == vaddr_leading_part_spec::<C>(self.prefix)
        &&& vaddr_leading_part_spec::<C>(self.prefix) == page_table_coverage_start_spec::<C>()
        &&& (self.in_locked_range() || self.level < self.guard_level) ==> forall|i: int|
            self.guard_level <= i < C::NR_LEVELS ==> #[trigger] pte_index_spec::<C>(
                self.va,
                (i + 1) as PagingLevel,
            ) == pte_index_spec::<C>(
                self.prefix,
                (i + 1) as PagingLevel,
            )
        // The continuations from the current level up to the guard level.
        // Extending MAX_NR_LEVELS requires more clauses here and in Cursor::wf.
        &&& self.level <= 4 <= self.guard_level ==> {
            &&& self.continuations.contains_key(3)
            &&& self.continuations[3].inv()
            &&& self.continuations[3].level() == 4
            &&& self.continuations[3].entry_own.parent_level
                == 5
            &&& self.in_locked_range() ==> pte_index_spec::<C>(self.va, 4)
                == self.continuations[3].idx
        }
        &&& self.level <= 3 <= self.guard_level ==> {
            &&& self.continuations.contains_key(2)
            &&& self.continuations[2].inv()
            &&& self.continuations[2].level() == 3
            &&& self.continuations[2].entry_own.parent_level == 4
            &&& self.in_locked_range() ==> pte_index_spec::<C>(self.va, 3)
                == self.continuations[2].idx
            &&& 4 <= self.guard_level ==> self.continuations[2].guard.inner.slot_vaddr()
                != self.continuations[3].guard.inner.slot_vaddr()
            &&& 3 < self.guard_level ==> {
                // Path consistency: child path = parent path pushed with parent's index
                &&& self.continuations[2].path() == self.continuations[3].path().push_tail(
                    self.continuations[3].idx as int,
                )
                // PTE consistency
                &&& self.continuations[2].entry_own.path.len()
                    == self.continuations[3].entry_own.node().tree_level + 1
                &&& self.continuations[2].entry_own.match_pte(
                    self.continuations[3].entry_own.node().ptes()[self.continuations[3].idx as int],
                    self.continuations[3].entry_own.node().level(),
                )
                &&& self.continuations[2].entry_own.parent_level
                    == self.continuations[3].entry_own.node().level()
                &&& self.continuations[2].entry_own.slot_snapshot()
                    == self.continuations[3].entry_own.node().slot_view@[self.continuations[3].idx as int]
            }
        }
        &&& self.level <= 2 <= self.guard_level ==> {
            &&& self.continuations.contains_key(1)
            &&& self.continuations[1].inv()
            &&& self.continuations[1].level() == 2
            &&& self.continuations[1].entry_own.parent_level == 3
            &&& self.in_locked_range() ==> pte_index_spec::<C>(self.va, 2)
                == self.continuations[1].idx
            &&& 3 <= self.guard_level ==> self.continuations[1].guard.inner.slot_vaddr()
                != self.continuations[2].guard.inner.slot_vaddr()
            &&& 4 <= self.guard_level ==> self.continuations[1].guard.inner.slot_vaddr()
                != self.continuations[3].guard.inner.slot_vaddr()
            &&& 2 < self.guard_level ==> {
                // Path consistency: child path = parent path pushed with parent's index
                &&& self.continuations[1].path() == self.continuations[2].path().push_tail(
                    self.continuations[2].idx as int,
                )
                // PTE consistency
                &&& self.continuations[1].entry_own.path.len()
                    == self.continuations[2].entry_own.node().tree_level + 1
                &&& self.continuations[1].entry_own.match_pte(
                    self.continuations[2].entry_own.node().ptes()[self.continuations[2].idx as int],
                    self.continuations[2].entry_own.node().level(),
                )
                &&& self.continuations[1].entry_own.parent_level
                    == self.continuations[2].entry_own.node().level()
                &&& self.continuations[1].entry_own.slot_snapshot()
                    == self.continuations[2].entry_own.node().slot_view@[self.continuations[2].idx as int]
            }
        }
        &&& self.level <= 1 <= self.guard_level ==> {
            &&& self.continuations.contains_key(0)
            &&& self.continuations[0].inv()
            &&& self.continuations[0].level() == 1
            &&& self.continuations[0].entry_own.parent_level == 2
            &&& self.in_locked_range() ==> pte_index_spec::<C>(self.va, 1)
                == self.continuations[0].idx
            &&& 2 <= self.guard_level ==> self.continuations[0].guard.inner.slot_vaddr()
                != self.continuations[1].guard.inner.slot_vaddr()
            &&& 3 <= self.guard_level ==> self.continuations[0].guard.inner.slot_vaddr()
                != self.continuations[2].guard.inner.slot_vaddr()
            &&& 4 <= self.guard_level ==> self.continuations[0].guard.inner.slot_vaddr()
                != self.continuations[3].guard.inner.slot_vaddr()
            &&& 1 < self.guard_level ==> {
                // Path consistency: child path = parent path pushed with parent's index
                &&& self.continuations[0].path() == self.continuations[1].path().push_tail(
                    self.continuations[1].idx as int,
                )
                // PTE consistency
                &&& self.continuations[0].entry_own.path.len()
                    == self.continuations[1].entry_own.node().tree_level + 1
                &&& self.continuations[0].entry_own.match_pte(
                    self.continuations[1].entry_own.node().ptes()[self.continuations[1].idx as int],
                    self.continuations[1].entry_own.node().level(),
                )
                &&& self.continuations[0].entry_own.parent_level
                    == self.continuations[1].entry_own.node().level()
                &&& self.continuations[0].entry_own.slot_snapshot()
                    == self.continuations[1].entry_own.node().slot_view@[self.continuations[1].idx as int]
            }
        }
    }
}

impl<'rcu, C: PageTableConfig> CursorOwner<'rcu, C> {
    /// Whether the VA range of the entry at `path` overlaps `barrier`. An
    /// entry's range is the part of the address space its parent maps through it.
    pub open spec fn overlaps_barrier(
        owner: EntryOwner<C>,
        path: TreePath<NR_ENTRIES>,
        barrier: Range<Vaddr>,
    ) -> bool {
        &&& (vaddr_of::<C>(path) as int) < barrier.end
        &&& barrier.start < vaddr_of::<C>(path) as int + page_size::<C>(owner.parent_level) as int
    }

    /// A node below the cursor's path has no live guard, and if its VA range
    /// overlaps the cursor's `barrier` range the cursor holds its lock cell:
    /// those are the nodes [`dfs_acquire_lock`] locked when the cursor was
    /// created, and the nodes the cursor has allocated in the range since.
    /// Nodes outside the range may be locked by other cursors.
    ///
    /// [`dfs_acquire_lock`]: crate::mm::page_table::cursor::locking
    pub open spec fn node_unlocked(guards: Guards, barrier: Range<Vaddr>) -> (spec_fn(
        EntryOwner<C>,
        TreePath<NR_ENTRIES>,
    ) -> bool) {
        |owner: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
            owner.is_node() ==> {
                &&& guards.unlocked(owner.node().slot_vaddr())
                &&& Self::overlaps_barrier(owner, path, barrier) ==> owner.node().held_in(guards)
            }
    }

    /// [`Self::node_unlocked`], except that the node at `addr` may have a guard.
    pub open spec fn node_unlocked_except(
        guards: Guards,
        addr: usize,
        barrier: Range<Vaddr>,
    ) -> (spec_fn(EntryOwner<C>, TreePath<NR_ENTRIES>) -> bool) {
        |owner: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
            owner.is_node() ==> {
                &&& owner.node().slot_vaddr() != addr ==> guards.unlocked(owner.node().slot_vaddr())
                &&& Self::overlaps_barrier(owner, path, barrier) ==> owner.node().held_in(guards)
            }
    }

    pub open spec fn map_full_tree(
        self,
        f: spec_fn(EntryOwner<C>, TreePath<NR_ENTRIES>) -> bool,
    ) -> bool {
        forall|i: int|
            #![trigger self.continuations[i]]
            self.level - 1 <= i < self.guard_level ==> { self.continuations[i].map_children(f) }
    }

    /// The cursor holds the lock cell of its current node.
    pub proof fn lemma_cur_node_locked(self, guards: Guards)
        requires
            self.nodes_locked(guards),
            guards.cells_wf(self.cells),
            1 <= self.level <= self.guard_level,
        ensures
            self.cur_node_cell_ok(),
    {
        assert(self.continuations[self.level - 1].node_locked(guards));
    }

    /// The address of the cursor's current node.
    pub open spec fn cur_node_addr(self) -> usize {
        self.continuations[self.level - 1].entry_own.node().slot_vaddr()
    }

    /// The cursor holds the lock cell of its current node, ready to be
    /// unlocked.
    pub open spec fn cur_node_cell_ok(self) -> bool {
        let node = self.continuations[self.level - 1].entry_own.node();
        &&& self.cells.contains_key(node.slot_vaddr())
        &&& self.cells[node.slot_vaddr()].lock_const() == node.meta_value().lock.constant()
        &&& self.cells[node.slot_vaddr()].inv_bundle()
    }

    /// While the cursor is in its barrier range, the entry it points to overlaps
    /// the barrier range, so if it is a node the cursor holds its lock cell.
    pub proof fn lemma_cur_entry_overlaps_barrier(self)
        requires
            self.inv(),
            self.in_barrier_va(),
        ensures
            Self::overlaps_barrier(
                self.cur_entry_owner(),
                self.continuations[self.level - 1].path().push_tail(self.index() as int),
                self.barrier_va,
            ),
    {
        self.lemma_in_barrier_va_level_le_guard_level();
        self.lemma_cur_slot_present();
        let cont = self.continuations[self.level - 1];
        self.cur_va_in_subtree_range();
        self.lemma_inv_continuation(self.level - 1);
        cont.lemma_inv_children_rel_unroll(self.index() as int);
        C::lemma_paging_consts_properties();
        crate::specs::arch::lemma_arch_specific_consts_properties::<C>();
        crate::specs::mm::page_table::cursor::page_size_lemmas::lemma_page_size_is_pow2_pte_index_bit_offset::<
            C,
        >(self.level);
        crate::specs::mm::page_table::cursor::page_size_lemmas::lemma_page_size_spec_values::<C>();
        vstd::arithmetic::power2::lemma2_to64();
        assert(self.cur_entry_owner().parent_level == self.level);
        assert(page_size::<C>(self.level) == page_size::<PagingConsts>(self.level));
        assert(self.cur_subtree().value().path == cont.path().push_tail(self.index() as int));
    }

    pub open spec fn children_not_locked(self, guards: Guards) -> bool {
        self.map_full_tree(Self::node_unlocked(guards, self.barrier_va))
    }

    pub proof fn lemma_children_not_locked_unroll(self, guards: Guards)
        requires
            self.children_not_locked(guards),
        ensures
            forall|i: int|
                #![trigger self.continuations[i]]
                self.level - 1 <= i < self.guard_level ==> self.continuations[i].map_children(
                    Self::node_unlocked(guards, self.barrier_va),
                ),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
    }

    pub open spec fn only_current_locked(self, guards: Guards) -> bool {
        self.map_full_tree(
            Self::node_unlocked_except(
                guards,
                self.cur_entry_owner().node().slot_vaddr(),
                self.barrier_va,
            ),
        )
    }

    pub proof fn lemma_never_drop_restores_children_not_locked(
        self,
        guard: PageTableGuard<'rcu, C>,
        guards0: Guards,
        guards1: Guards,
    )
        requires
            self.inv(),
            self.only_current_locked(guards0),
            guards0.lock_held(guard.inner.slot_vaddr()),
            guards1.guards == guards0.guards.remove(guard.inner.slot_vaddr()),
            guards1.held == guards0.held,
            self.cur_entry_owner().is_node(),
            guard.inner.slot_vaddr() == self.cur_entry_owner().node().slot_vaddr(),
        ensures
            self.children_not_locked(guards1),
    {
        let current_addr = self.cur_entry_owner().node().slot_vaddr();
        let f = Self::node_unlocked_except(guards0, current_addr, self.barrier_va);
        let g = Self::node_unlocked(guards1, self.barrier_va);

        self.lemma_map_children_implies(f, g);
    }

    pub open spec fn nodes_locked(self, guards: Guards) -> bool {
        forall|i: int|
            #![trigger self.continuations[i]]
            self.level - 1 <= i < self.guard_level ==> { self.continuations[i].node_locked(guards) }
    }

    pub open spec fn index(self) -> usize {
        self.continuations[self.level - 1].idx
    }

    pub open spec fn inc_index(self) -> Self {
        Self {
            continuations: self.continuations.insert(
                self.level - 1,
                self.continuations[self.level - 1].inc_index(),
            ),
            va: vaddr_replace_pte_index_spec::<C>(
                self.va,
                self.level,
                self.continuations[self.level - 1].inc_index().idx as int,
            ),
            ..self
        }
    }

    /// Advances to the next slot boundary in one ghost update, without exposing an unaligned intermediate VA.
    #[verifier::spinoff_prover]
    pub proof fn do_inc_index_and_zero(tracked &mut self)
        requires
            old(self).inv(),
            old(self).level <= old(self).guard_level,
            old(self).in_barrier_va(),
            old(self).continuations[old(self).level - 1].idx + 1 < NR_ENTRIES,
            old(self).level == C::NR_LEVELS ==> (old(self).continuations[old(self).level - 1].idx
                + 1) <= C::TOP_LEVEL_INDEX_RANGE.end,
        ensures
            final(self).inv(),
            *final(self) == old(self).inc_index().zero_below_level(),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        lemma_page_table_managed_index_bounds::<C>(old(self).va);
        old(self).lemma_cur_pte_index();
        lemma_inc_slot_indices::<C>(old(self).va, old(self).level);
        old(self).lemma_inc_index_va();
        old(self).inc_and_zero_increases_va();
        lemma_align_down_indices::<C>(old(self).inc_index().va, old(self).level);
        lemma_page_size_divides::<C>(old(self).level, C::NR_LEVELS);
        lemma_nat_align_down_within_block(
            old(self).va as nat,
            page_size::<C>(old(self).level) as nat,
            page_size::<C>(C::NR_LEVELS) as nat,
        );
        let level = old(self).level;
        let next = old(self).inc_index().va;
        assert(next == old(self).va + page_size::<C>(level));
        assert(old(self).inc_index().zero_below_level().va == nat_align_down(
            next as nat,
            page_size::<C>(level) as nat,
        ) as Vaddr);
        let tracked mut cont = self.continuations.tracked_remove(self.level - 1);
        cont.do_inc_index();
        self.va = old(self).inc_index().zero_below_level().va;
        lemma_page_table_managed_index_bounds::<C>(self.va);
        self.continuations.tracked_insert(self.level - 1, cont);
        assert(self.continuations == old(self).continuations.insert(self.level - 1, cont));
        if self.in_barrier_va() {
            old(self).lemma_barrier_va_bounds(self.va);
        }
        assert forall|i: PagingLevel|
            level <= i <= C::NR_LEVELS implies #[trigger] pte_index_spec::<C>(self.va, i)
            == pte_index_spec::<C>(old(self).va, i) + if i == level {
            1int
        } else {
            0int
        } by {
            lemma_inc_slot_indices::<C>(old(self).va, level);
            assert(pte_index_spec::<C>(next, i) == pte_index_spec::<C>(old(self).va, i) + if i
                == level {
                1int
            } else {
                0int
            });
            lemma_align_down_indices::<C>(next, level);
            assert(self.va == vstd_extra::arithmetic::nat_align_down(
                next as nat,
                page_size::<C>(level) as nat,
            ) as Vaddr);
            assert(pte_index_spec::<C>(self.va, i) == pte_index_spec::<C>(next, i));
        };
        if self.level <= 1 <= self.guard_level {
            assert(self.in_locked_range() ==> pte_index_spec::<C>(self.va, 1)
                == self.continuations[0].idx);
        }
        if self.level <= 2 <= self.guard_level {
            assert(self.in_locked_range() ==> pte_index_spec::<C>(self.va, 2)
                == self.continuations[1].idx);
        }
        if self.level <= 3 <= self.guard_level {
            assert(self.in_locked_range() ==> pte_index_spec::<C>(self.va, 3)
                == self.continuations[2].idx);
        }
        if self.level <= 4 <= self.guard_level {
            assert(self.in_locked_range() ==> pte_index_spec::<C>(self.va, 4)
                == self.continuations[3].idx);
        }
    }

    pub proof fn lemma_inv_continuation(self, i: int)
        requires
            self.inv(),
            self.level - 1 <= i < self.guard_level,
        ensures
            self.continuations.contains_key(i),
            self.continuations[i].inv(),
            self.continuations[i].children.len() == NR_ENTRIES,
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
    }

    /// The path of every continuation extends the guard node's path.
    pub proof fn lemma_cont_path_extends_guard(self, i: int)
        requires
            self.inv(),
            self.level - 1 <= i < self.guard_level,
        ensures
            self.continuations[i].path().len() == C::NR_LEVELS - 1 - i,
            forall|k: int|
                0 <= k < C::NR_LEVELS - self.guard_level ==> #[trigger] self.continuations[i].path()[k]
                    == self.continuations[self.guard_level - 1].path()[k],
            i + 1 < self.guard_level ==> self.continuations[i].path()[C::NR_LEVELS
                - self.guard_level] == self.continuations[self.guard_level - 1].idx,
        decreases self.guard_level - i,
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        self.lemma_inv_continuation(i);
        if i + 1 < self.guard_level {
            self.lemma_cont_path_extends_guard(i + 1);
            let parent = self.continuations[i + 1];
            assert(self.continuations[i].path() == parent.path().push_tail(parent.idx as int)) by {
                if i == 2 {
                } else if i == 1 {
                } else {
                    assert(i == 0);
                }
            }
        }
    }

    pub open spec fn view_mappings(self) -> Set<Mapping> {
        self.continuations.filter_keys(|k| self.level - 1 <= k < self.guard_level).map_values(
            |cont: CursorContinuation<'rcu, C>| cont.view_mappings(),
        ).values().flatten()
    }

    pub broadcast proof fn lemma_view_mappings_contains(self)
        requires
            1 <= self.level <= C::NR_LEVELS,
        ensures
            #![trigger self.view_mappings()]
            forall|m: Mapping| #[trigger]
                self.view_mappings().contains(m) ==> exists|i: int|
                    #![trigger self.continuations[i]]
                    self.level - 1 <= i < self.guard_level
                        && self.continuations[i].view_mappings().contains(m),
    {
        broadcast use vstd::map_lib::group_map_properties;

    }

    pub broadcast proof fn lemma_view_mappings_intro(self, m: Mapping, i: int)
        requires
            1 <= self.level <= C::NR_LEVELS,
            self.level - 1 <= i < self.guard_level,
            self.continuations.contains_key(i),
            #[trigger] self.continuations[i].view_mappings().contains(m),
        ensures
            self.view_mappings().contains(m),
    {
        broadcast use vstd::map_lib::group_map_properties;

        let filtered = self.continuations.filter_keys(|k| self.level - 1 <= k < self.guard_level);
        let mapped = filtered.map_values(|cont: CursorContinuation<'rcu, C>| cont.view_mappings());
        let values = mapped.values();
        assert(values.contains(mapped[i]));
    }

    /// The guard node's subtree, with the cursor's path put back together.
    pub open spec fn as_page_table_owner(self) -> PageTableOwner<C> {
        self.restore_to_level(self.guard_level).as_page_table_owner()
    }

    /// Reassembles the cursor chain through an actual page-table level.
    pub open spec fn restore_to_level(self, level: PagingLevel) -> CursorContinuation<'rcu, C>
        decreases level,
    {
        if level <= self.level {
            self.continuations[self.level - 1]
        } else {
            self.continuations[level - 1].restore(
                self.restore_to_level((level - 1) as PagingLevel),
            ).0
        }
    }

    pub open spec fn cur_entry_owner(self) -> EntryOwner<C> {
        self.cur_subtree().value()
    }

    /// The slot the cursor points at is present. Inside its range, the
    /// cursor's invariant guarantees it ([`Self::lemma_cur_slot_present`]).
    pub open spec fn cur_present(self) -> bool {
        self.continuations[self.level - 1].children[self.index() as int] is Some
    }

    pub open spec fn cur_subtree(self) -> OwnerSubtree<C> {
        self.continuations[self.level - 1].children[self.index() as int]->0
    }

    /// Proves `clone_requires` for the item reconstructed from the current frame entry.
    pub proof fn lemma_cur_frame_clone_requires(
        self,
        item: C::Item,
        pa: Paddr,
        level: PagingLevel,
        prop: PageProperty,
        regions: MetaRegionOwners,
    )
        requires
            self.cur_present(),
            self.inv(),
            regions.inv(),
            self.metaregion_sound(regions),
            self.cur_entry_owner().is_frame(),
            pa == self.cur_entry_owner().frame().mapped_pa,
            C::item_from_raw(pa, level, prop, C::item_into_raw(item).3) == item,
            C::item_into_raw(item).3@ == self.cur_entry_owner().frame_permission(),
            valid_frame_paddr(pa),
            C::raw_item_well_formed((pa, level, prop, C::item_into_raw(item).3)),
            // The recorded entry trackedness matches the item being cloned.
            (C::item_into_raw(item).3@ is Some) == self.cur_entry_owner().frame_is_tracked(),
            // Saturation aborts (Arc-style) via `inc_ref_count`'s diverging panic.
            allowed_to_panic_if(
                (C::item_into_raw(item).3@ is Some) && regions.slot_owner(pa).ref_count()
                    >= REF_COUNT_MAX,
            ),
        ensures
            item.clone_requires(regions),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let cont = self.continuations[self.level - 1];
        cont.lemma_map_children_unroll(
            PageTableOwner::<C>::metaregion_sound_pred(regions),
            cont.idx as int,
        );
        C::lemma_clone_requires_concrete(item, pa, level, prop, regions);
    }

    /// Incrementing the ref count of the current frame preserves `regions.inv()` and
    /// `self.metaregion_sound(new_regions)`.
    pub proof fn lemma_clone_item_preserves_invariants(
        self,
        old_regions: MetaRegionOwners,
        new_regions: MetaRegionOwners,
        idx: int,
    )
        requires
            self.inv(),
            self.metaregion_sound(old_regions),
            old_regions.inv(),
            self.cur_entry_owner().is_frame(),
            idx == frame_to_index(self.cur_entry_owner().frame().mapped_pa),
            old_regions.slot_owners.contains_key(idx),
            new_regions.slot_owners.contains_key(idx),
            // rc at idx is incremented by 1
            new_regions.ref_count(idx) == old_regions.ref_count(idx) + 1,
            // All other inner_perms fields at idx are identical (same tracked object)
            new_regions.slot_owners[idx].ref_count_perm.id()
                == old_regions.slot_owners[idx].ref_count_perm.id(),
            new_regions.slot_owners[idx].metadata_perm.id()
                == old_regions.slot_owners[idx].metadata_perm.id(),
            new_regions.slot_owners[idx].metadata_perm()
                == old_regions.slot_owners[idx].metadata_perm(),
            new_regions.slot_owners[idx].metadata_perm.frac() + 1
                == old_regions.slot_owners[idx].metadata_perm.frac(),
            new_regions.slot_owners[idx].in_list_perm == old_regions.slot_owners[idx].in_list_perm,
            // Other MetaSlotOwner fields at idx unchanged
            new_regions.slot_owners[idx].paths_in_pt == old_regions.slot_owners[idx].paths_in_pt,
            new_regions.slot_owners[idx].slot_vaddr == old_regions.slot_owners[idx].slot_vaddr,
            new_regions.slot_owners[idx].usage == old_regions.slot_owners[idx].usage,
            // All other slot_owners unchanged
            new_regions.slot_owners.dom() == old_regions.slot_owners.dom(),
            forall|i: int|
                #![trigger new_regions.slot_owners[i]]
                i != idx && old_regions.slot_owners.contains_key(i) ==> new_regions.slot_owners[i]
                    == old_regions.slot_owners[i],
            // slots map unchanged
            new_regions.slots == old_regions.slots,
            new_regions.parentage == old_regions.parentage,
            new_regions.inv(),
            // obligation ledger unchanged (clone bumps a ref count only)
            // rc overflow guard: old rc is a normal shared count; the bumped rc fits
            // in the valid `[1, REF_COUNT_MAX]` range. The `<=` form (vs strict `<`)
            // matches what callers actually have: post-`clone_item`, the new rc is
            // bounded by the slot's `inv()` (which permits `rc == REF_COUNT_MAX`).
            0 < old_regions.ref_count(idx),
            old_regions.ref_count(idx) + 1 <= REF_COUNT_MAX,
        ensures
            new_regions.inv(),
            self.metaregion_sound(new_regions),
    {
        self.lemma_metaregion_slot_owners_rc_increment(old_regions, new_regions, idx);
    }

    /// A new frame subtree at the current position has mappings equal to the singleton
    /// mapping covering the current slot range.
    pub proof fn lemma_new_child_mappings_eq_target(
        self,
        new_subtree: OwnerSubtree<C>,
        pa: Paddr,
        level: PagingLevel,
        prop: PageProperty,
    )
        requires
            self.inv(),
            self.in_barrier_va(),
            level == self.level,
            new_subtree.inv(),
            new_subtree.value().is_frame(),
            new_subtree.value().path == self.continuations[self.level - 1].path().push_tail(
                self.continuations[self.level - 1].idx as int,
            ),
            new_subtree.value().frame().mapped_pa == pa,
            new_subtree.value().frame().prop == prop,
        ensures
            PageTableOwner(new_subtree)@.mappings
                == set![Mapping {
                va_range: self@.cur_slot_range(page_size::<C>(level)),
                pa_range: pa..(pa + page_size::<C>(level)) as usize,
                page_size: page_size::<C>(level),
                property: prop,
            }],
    {
        self.lemma_in_barrier_va_level_le_guard_level();
        self.lemma_cur_slot_present();
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        self.cur_va_in_subtree_range();
    }

    /// VA interval covered by the locked node at `guard_level`, starting at `prefix`.
    /// Integer endpoints can represent the end of the address space.
    pub open spec fn locked_range(self) -> Range<int> {
        let size = page_size::<C>((self.guard_level + 1) as PagingLevel) as int;
        Range { start: self.prefix as int, end: self.prefix as int + size }
    }

    /// Whether the current VA lies in the guard node's VA interval.
    pub open spec fn in_locked_range(self) -> bool {
        self.locked_range().start <= self.va < self.locked_range().end
    }

    /// Whether the current VA belongs to the range requested when creating the cursor.
    pub open spec fn in_barrier_va(self) -> bool {
        self.barrier_va.start <= self.va < self.barrier_va.end
    }

    /// Whether the current VA has reached or passed the requested range's end.
    pub open spec fn at_or_past_barrier_end(self) -> bool {
        self.va >= self.barrier_va.end
    }

    /// Active cursor addresses select a root entry in the configured index range.
    pub proof fn lemma_in_barrier_va_top_index_bounds(self)
        requires
            self.inv(),
            self.in_barrier_va(),
        ensures
            C::TOP_LEVEL_INDEX_RANGE.start <= pte_index_spec::<C>(self.va, C::NR_LEVELS)
                < C::TOP_LEVEL_INDEX_RANGE.end,
    {
        self.lemma_barrier_va_bounds(self.va);
    }

    pub proof fn lemma_in_barrier_va_level_le_guard_level(self)
        requires
            self.inv(),
            self.in_barrier_va(),
        ensures
            self.level <= self.guard_level,
    {
    }

    /// The structural locked range spans the full guard node.
    pub proof fn lemma_locked_range_span(self)
        requires
            self.inv(),
        ensures
            self.locked_range().start == self.prefix,
            self.locked_range().end == self.prefix + page_size::<C>(
                (self.guard_level + 1) as PagingLevel,
            ),
            self.prefix % page_size::<C>((self.guard_level + 1) as PagingLevel) == 0,
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        lemma_lower_indices_aligned::<C>(self.prefix, (self.guard_level + 1) as PagingLevel);
    }

    pub proof fn lemma_prefix_aligned_to_guard_level(self)
        requires
            self.inv(),
        ensures
            self.prefix as nat % page_size::<C>(self.guard_level) as nat == 0,
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        lemma_lower_indices_aligned::<C>(self.prefix, self.guard_level);
    }

    /// While the cursor is in its guard node, the guard-level node selected
    /// by its VA is the guard node, and it contains the whole barrier range.
    /// So `jump` always finds its target by the guard level.
    pub proof fn lemma_jump_target_in_guard_node(self, va: Vaddr)
        requires
            self.inv(),
            self.in_locked_range(),
            self.barrier_va.start <= va < self.barrier_va.end,
            va % C::BASE_PAGE_SIZE == 0,
        ensures
            nat_align_down(
                self.va as nat,
                page_size::<C>((self.guard_level + 1) as PagingLevel) as nat,
            ) == self.prefix,
            self.prefix <= va,
            va - self.prefix < page_size::<C>((self.guard_level + 1) as PagingLevel),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        self.lemma_locked_range_span();
        self.lemma_barrier_va_bounds(va);
        let ps = page_size::<C>((self.guard_level + 1) as PagingLevel) as int;
        lemma_page_size_ge_base::<C>((self.guard_level + 1) as PagingLevel);
        let k = self.prefix as int / ps;
        lemma_fundamental_div_mod(self.prefix as int, ps);
        let r = self.va as int - self.prefix as int;
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(k, r, ps);
        vstd::arithmetic::div_mod::lemma_small_mod(r as nat, ps as nat);
    }

    /// Guard-level headroom bounds active slot arithmetic without excluding the final top-level slot.
    pub proof fn lemma_va_plus_page_size_no_overflow(self, level: PagingLevel)
        requires
            self.inv(),
            self.in_barrier_va(),
            1 <= level <= self.guard_level,
        ensures
            self.va + page_size::<C>(level) <= usize::MAX,
            self.va + page_size::<C>(level) < page_table_coverage_end_spec::<C>(),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        lemma_leading_bits_properties::<C>();
        lemma_page_size_is_pow2_pte_index_bit_offset::<C>((C::NR_LEVELS + 1) as PagingLevel);
        lemma_page_size_monotone::<C>(level, self.guard_level);
        vstd::arithmetic::power2::lemma2_to64();
        vstd::layout::unsigned_int_max_values();
    }

    pub proof fn lemma_locked_range_page_aligned(self)
        requires
            self.inv(),
        ensures
            self.locked_range().end % (PAGE_SIZE as int) == 0,
            self.locked_range().start % (PAGE_SIZE as int) == 0,
    {
        self.lemma_locked_range_span();
        lemma_page_size_base::<C>();
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        lemma_page_size_divides::<C>(1, (self.guard_level + 1) as PagingLevel);
        lemma_fundamental_div_mod(
            page_size::<C>((self.guard_level + 1) as PagingLevel) as int,
            PAGE_SIZE as int,
        );
        assert(self.locked_range().start % (PAGE_SIZE as int) == 0);
        assert(page_size::<C>((self.guard_level + 1) as PagingLevel) % PAGE_SIZE == 0);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            self.prefix as int,
            page_size::<C>((self.guard_level + 1) as PagingLevel) as int,
            PAGE_SIZE as int,
        );
    }

    pub proof fn lemma_cur_subtree_inv(self)
        requires
            self.cur_present(),
            self.inv(),
        ensures
            self.cur_subtree().inv(),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let cont = self.continuations[self.level - 1];
        cont.lemma_inv_children_unroll(cont.idx as int)
    }

    /// Constructs an absent subtree that fits the cursor's current slot.
    pub proof fn tracked_new_absent_subtree(self) -> (tracked res: OwnerSubtree<C>)
        requires
            self.cur_present(),
            self.inv(),
        ensures
            res.inv(),
            res.value().is_absent(),
            res.level() == self.continuations[self.level - 1].tree_level + 1,
            res.value().path.len() <= C::NR_LEVELS,
            res.value().parent_level == self.continuations[self.level
                - 1].child().value().parent_level,
            res.value().path == self.continuations[self.level - 1].path().push_tail(
                self.continuations[self.level - 1].idx as int,
            ),
            res == OwnerSubtree::new_val(res.value(), res.level() as nat),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let cont = self.continuations[self.level - 1];
        self.lemma_inv_continuation(self.level - 1);

        cont.lemma_inv_children_unroll(cont.idx as int);
        cont.lemma_inv_children_rel_unroll(cont.idx as int);

        let tracked entry = EntryOwner::tracked_new_absent(self.cur_entry_owner().path, self.level);

        let tracked subtree = OwnerSubtree::tracked_new_val(entry, cont.tree_level + 1);
        subtree
    }

    /// If the current entry is absent, `!self@.present()`.
    pub proof fn lemma_cur_entry_absent_not_present(self)
        requires
            self.inv(),
            self.in_barrier_va(),
            self.cur_entry_owner().is_absent(),
        ensures
            !self@.present(),
    {
        self.lemma_in_barrier_va_level_le_guard_level();
        self.lemma_cur_slot_present();
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let cur_va = self.cur_va();

        assert forall|m: Mapping| self.view_mappings().contains(m) implies !(m.va_range.start
            <= cur_va < m.va_range.end) by {
            if m.va_range.start <= cur_va < m.va_range.end {
                self.mapping_covering_cur_va_from_cur_subtree(m);
            }
        };

        let filtered = self@.mappings.filter(
            |m: Mapping| m.va_range.start <= self@.cur_va < m.va_range.end,
        );
        assert(filtered == set![]) by {};
    }

    /// Generalises `lemma_cur_entry_absent_not_present` to any empty subtree.
    pub proof fn lemma_cur_subtree_empty_not_present(self)
        requires
            self.inv(),
            self.in_barrier_va(),
            PageTableOwner(self.cur_subtree()).view_rec(self.cur_subtree().value().path) =~= set![],
        ensures
            !self@.present(),
    {
        let cur_va = self.cur_va();

        assert forall|m: Mapping| self.view_mappings().contains(m) implies !(m.va_range.start
            <= cur_va < m.va_range.end) by {
            if m.va_range.start <= cur_va < m.va_range.end {
                self.mapping_covering_cur_va_from_cur_subtree(m);
            }
        };

        let filtered = self@.mappings.filter(
            |m: Mapping| m.va_range.start <= self@.cur_va < m.va_range.end,
        );
        assert(filtered == set![]) by {};
    }

    pub proof fn lemma_cur_entry_frame_present(self)
        requires
            self.inv(),
            self.in_barrier_va(),
            self.cur_entry_owner().is_frame(),
        ensures
            self@.present(),
            self@.query(
                self.cur_entry_owner().frame().mapped_pa,
                page_size::<C>(self.cur_entry_owner().parent_level),
                self.cur_entry_owner().frame().prop,
            ),
    {
        self.lemma_in_barrier_va_level_le_guard_level();
        self.lemma_cur_slot_present();
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        self.view_preserves_inv();
        let subtree = self.cur_subtree();
        let path = subtree.value().path;
        let frame = self.cur_entry_owner().frame();
        let pt_level = C::NR_LEVELS + 1 - path.len();
        let cont = self.continuations[self.level - 1];

        let m = Mapping {
            va_range: Range {
                start: vaddr_of::<C>(path) as int,
                end: vaddr_of::<C>(path) + page_size::<C>(pt_level as PagingLevel),
            },
            pa_range: Range {
                start: frame.mapped_pa,
                end: (frame.mapped_pa + page_size::<C>(pt_level as PagingLevel)) as Paddr,
            },
            page_size: page_size::<C>(pt_level as PagingLevel),
            property: frame.prop,
        };
        cont.lemma_view_mappings_intro(m, cont.idx as int);
        self.lemma_view_mappings_intro(m, self.level - 1);
        assert(m.va_range.start <= self@.cur_va < m.va_range.end) by {
            self.cur_va_in_subtree_range();
        };

        let filtered = self@.mappings.filter(
            |m2: Mapping| m2.va_range.start <= self@.cur_va < m2.va_range.end,
        );
        lemma_set_contains_len(filtered, m);
        // Non-overlap makes the covering mapping unique, so `choose` returns this frame.
        let queried = self@.query_mapping();
        assert(filtered.contains(queried));
        assert(queried == m);
    }

    /// The entry_own at each continuation level satisfies `metaregion_sound`.
    #[verifier::opaque]
    pub open spec fn path_metaregion_sound(self, regions: MetaRegionOwners) -> bool {
        forall|i: int|
            #![trigger self.continuations[i]]
            self.level - 1 <= i < self.guard_level ==> self.continuations[i].entry_own.metaregion_sound(
                regions,
            )
    }

    pub open spec fn metaregion_sound(self, regions: MetaRegionOwners) -> bool {
        &&& self.map_full_tree(
            |entry_owner: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
                entry_owner.metaregion_sound(regions),
        )
        &&& self.path_metaregion_sound(regions)
    }

    pub proof fn lemma_metaregion_preserved(
        self,
        other: Self,
        regions0: MetaRegionOwners,
        regions1: MetaRegionOwners,
    )
        requires
            self.inv(),
            self.metaregion_sound(regions0),
            self.level == other.level,
            self.guard_level == other.guard_level,
            self.continuations =~= other.continuations,
            OwnerSubtree::implies(
                PageTableOwner::<C>::metaregion_sound_pred(regions0),
                PageTableOwner::<C>::metaregion_sound_pred(regions1),
            ),
        ensures
            other.metaregion_sound(regions1),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let f = PageTableOwner::metaregion_sound_pred(regions0);
        let g = PageTableOwner::metaregion_sound_pred(regions1);

        assert forall|i: int| #![auto] self.level - 1 <= i < self.guard_level implies {
            other.continuations[i].map_children(g)
        } by {
            reveal(CursorContinuation::map_children);
            let cont = self.continuations[i];
            assert forall|j: int|
                0 <= j < NR_ENTRIES
                    && #[trigger] cont.children[j] is Some implies cont.children[j].unwrap().subtree_satisfies(
            cont.path().push_tail(j), g) by {
                cont.children[j].unwrap().lemma_subtree_satisfies_implies(
                    cont.path().push_tail(j),
                    f,
                    g,
                );
            };
        };
        assert(other.path_metaregion_sound(regions1)) by {
            reveal(CursorOwner::path_metaregion_sound);
            assert forall|i: int|
                #![trigger other.continuations[i]]
                self.level - 1 <= i
                    < self.guard_level implies other.continuations[i].entry_own.metaregion_sound(
                regions1,
            ) by {
                let eo = self.continuations[i].entry_own;
                assert(g(eo, self.continuations[i].path()));
            };
        };
    }

    /// Transfers `metaregion_sound` when `slot_owners` is preserved.
    pub proof fn lemma_metaregion_slot_owners_preserved(
        self,
        regions0: MetaRegionOwners,
        regions1: MetaRegionOwners,
    )
        requires
            self.inv(),
            self.metaregion_sound(regions0),
            regions0.slot_owners =~= regions1.slot_owners,
            forall|k: int|
                regions0.slots.contains_key(k) ==> #[trigger] regions1.slots.contains_key(k),
            forall|k: int|
                regions0.slots.contains_key(k) ==> regions0.slots[k]
                    == #[trigger] regions1.slots[k],
            // Who is whose child did not change either.
            regions0.parentage_auth() == regions1.parentage_auth(),
            forall|p: Paddr|
                regions0.parentage@.contains_key(p) == #[trigger] regions1.parentage@.contains_key(
                    p,
                ),
        ensures
            self.metaregion_sound(regions1),
    {
        let f = PageTableOwner::<C>::metaregion_sound_pred(regions0);
        let g = PageTableOwner::<C>::metaregion_sound_pred(regions1);
        assert(OwnerSubtree::implies(f, g)) by {
            assert forall|entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
                entry.inv() && f(entry, path) implies #[trigger] g(entry, path) by {
                entry.metaregion_sound_slot_owners_only(regions0, regions1);
            };
        };
        self.lemma_metaregion_preserved(self, regions0, regions1);
    }

    pub proof fn lemma_metaregion_slot_owners_rc_increment(
        self,
        regions0: MetaRegionOwners,
        regions1: MetaRegionOwners,
        idx: int,
    )
        requires
            self.inv(),
            self.metaregion_sound(regions0),
            regions0.inv(),
            regions1.slots == regions0.slots,
            regions1.parentage == regions0.parentage,
            regions1.slot_owners.dom() == regions0.slot_owners.dom(),
            regions1.ref_count(idx) == regions0.ref_count(idx) + 1,
            regions1.slot_owners[idx].ref_count_perm.id()
                == regions0.slot_owners[idx].ref_count_perm.id(),
            regions1.slot_owners[idx].metadata_perm.id()
                == regions0.slot_owners[idx].metadata_perm.id(),
            regions1.slot_owners[idx].metadata_perm() == regions0.slot_owners[idx].metadata_perm(),
            regions1.slot_owners[idx].metadata_perm.frac() + 1
                == regions0.slot_owners[idx].metadata_perm.frac(),
            regions1.slot_owners[idx].in_list_perm == regions0.slot_owners[idx].in_list_perm,
            regions1.slot_owners[idx].paths_in_pt == regions0.slot_owners[idx].paths_in_pt,
            regions1.slot_owners[idx].slot_vaddr == regions0.slot_owners[idx].slot_vaddr,
            regions1.slot_owners[idx].usage == regions0.slot_owners[idx].usage,
            regions1.ref_count(idx) != REF_COUNT_UNUSED,
            // Bumped rc stays in the SHARED range (needed for the node branch).
            regions1.ref_count(idx) <= REF_COUNT_MAX,
            regions1.inv(),
            forall|i: int|
                #![trigger regions1.slot_owners[i]]
                i != idx && regions0.slot_owners.contains_key(i) ==> regions1.slot_owners[i]
                    == regions0.slot_owners[i],
        ensures
            self.metaregion_sound(regions1),
    {
        let f = PageTableOwner::<C>::metaregion_sound_pred(regions0);
        let g = PageTableOwner::<C>::metaregion_sound_pred(regions1);
        assert(OwnerSubtree::implies(f, g)) by {
            assert forall|entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
                entry.inv() && f(entry, path) implies #[trigger] g(entry, path) by {
                if entry.is_frame() {
                    let pa = entry.frame().mapped_pa;
                    C::lemma_perm_well_formed_with_region_preserved(
                        pa,
                        Tracked(entry.frame_permission()),
                        regions0,
                        regions1,
                    );
                }
            };
        };
        self.lemma_metaregion_preserved(self, regions0, regions1);
    }

    /// The continuation entry at `i` satisfies `metaregion_sound`.
    pub proof fn lemma_cont_entry_metaregion_at(self, regions: MetaRegionOwners, i: int)
        requires
            self.inv(),
            self.metaregion_sound(regions),
            self.level - 1 <= i < self.guard_level,
        ensures
            self.continuations[i].entry_own.metaregion_sound(regions),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        reveal(CursorOwner::path_metaregion_sound);
    }

    pub open spec fn new(
        owner_subtree: OwnerSubtree<C>,
        barrier_va: Range<Vaddr>,
        guard: PageTableGuard<'rcu, C>,
    ) -> Self {
        let va = barrier_va.start;
        let idx = pte_index_spec::<C>(va, C::NR_LEVELS);
        Self {
            level: C::NR_LEVELS,
            continuations: Map::empty().insert(
                C::NR_LEVELS - 1,
                CursorContinuation::new(owner_subtree, idx, guard),
            ),
            cells: Map::empty(),
            va,
            barrier_va,
            guard_level: C::NR_LEVELS,
            prefix: nat_align_down(
                va as nat,
                page_size::<C>((C::NR_LEVELS + 1) as PagingLevel) as nat,
            ) as Vaddr,
        }
    }

    pub proof fn tracked_new(
        tracked owner_subtree: OwnerSubtree<C>,
        barrier_va: Range<Vaddr>,
        guard: PageTableGuard<'rcu, C>,
    ) -> tracked Self
        returns
            Self::new(owner_subtree, barrier_va, guard),
    {
        let ghost va = barrier_va.start;
        let ghost idx = pte_index_spec::<C>(va, C::NR_LEVELS);
        let tracked continuation = CursorContinuation::tracked_new(owner_subtree, idx, guard);
        let tracked mut continuations = Map::tracked_empty();
        continuations.tracked_insert(C::NR_LEVELS - 1, continuation);
        let tracked cells = Map::tracked_empty();
        Self {
            level: C::NR_LEVELS,
            continuations,
            cells,
            va,
            barrier_va,
            guard_level: C::NR_LEVELS,
            prefix: nat_align_down(
                va as nat,
                page_size::<C>((C::NR_LEVELS + 1) as PagingLevel) as nat,
            ) as Vaddr,
        }
    }

    pub broadcast group group_lemmas {
        CursorOwner::lemma_view_mappings_contains,
        CursorOwner::lemma_view_mappings_intro,
    }
}

pub ghost struct CursorView<C: PageTableConfig> {
    pub cur_va: Vaddr,
    pub mappings: Set<Mapping>,
    pub phantom: PhantomData<C>,
}

impl<'rcu, C: PageTableConfig> View for CursorOwner<'rcu, C> {
    type V = CursorView<C>;

    open spec fn view(&self) -> Self::V {
        CursorView { cur_va: self.cur_va(), mappings: self.view_mappings(), phantom: PhantomData }
    }
}

impl<C: PageTableConfig> Inv for CursorView<C> {
    open spec fn inv(self) -> bool {
        &&& mappings_well_formed(
            self.mappings,
        )
        // Config-aware VA range: user page tables live in `[0, 2^47)`,
        // kernel page tables in `[0xffff_8000_…, usize::MAX]`, etc.
        // Managed bounds account for the configured upper bits and top-level index range,
        // so `Mapping::inv` can stay config-agnostic.
        &&& forall|m: Mapping|
            #![auto]
            self.mappings.contains(m) ==> {
                &&& page_table_managed_start_spec::<C>() <= m.va_range.start
                &&& m.va_range.end <= page_table_managed_end_spec::<C>()
            }
        &&& self.non_overlapping()
    }
}

impl<C: PageTableConfig> CursorView<C> {
    /// Mappings in the view are non-overlapping. This is a consequence of the
    /// page table tree structure: distinct paths map to disjoint VA ranges.
    pub open spec fn non_overlapping(self) -> bool {
        mappings_disjoint_vaddrs(self.mappings)
    }
}

/// Every mapping in a cursor's view has its VA range within the page
/// table's managed range.
pub proof fn lemma_view_in_vaddr_range<'rcu, C: PageTableConfig>(owner: &CursorOwner<'rcu, C>)
    requires
        owner.inv(),
    ensures
        forall|m: Mapping|
            #![auto]
            owner.view_mappings().contains(m) ==> {
                &&& page_table_managed_start_spec::<C>() <= m.va_range.start
                &&& m.va_range.end <= page_table_managed_end_spec::<C>()
            },
{
    C::lemma_paging_consts_properties();
    C::lemma_page_table_config_constant_properties();

    lemma_page_table_managed_bounds::<C>();
    let end = C::TOP_LEVEL_INDEX_RANGE.end as int;

    assert forall|m: Mapping| #[trigger] owner.view_mappings().contains(m) implies {
        &&& page_table_managed_start_spec::<C>() <= m.va_range.start
        &&& m.va_range.end <= page_table_managed_end_spec::<C>()
    } by {
        let i = choose|i: int|
            owner.level - 1 <= i < owner.guard_level && (
            #[trigger] owner.continuations[i]).view_mappings().contains(m);
        let cont = owner.continuations[i];
        let j = choose|j: int|
            0 <= j < cont.children.len() && #[trigger] cont.children[j] is Some && PageTableOwner(
                cont.children[j].unwrap(),
            ).view_rec(cont.path().push_tail(j)).contains(m);
        let child = PageTableOwner(cont.children[j].unwrap());
        let p = cont.path().push_tail(j);
        let pidx = p[0] as int;
        // The top-level index of the path is in the configured range: above
        // the guard node it is the prefix's, and at the root the
        // invariant bounds it.
        owner.lemma_inv_continuation(i);
        owner.lemma_cont_path_extends_guard(i);
        cont.path().lemma_push_tail_index(j);
        if owner.guard_level < C::NR_LEVELS {
            lemma_page_table_managed_index_bounds::<C>(owner.prefix);
            assert(p[0] == cont.path()[0]);
            assert(cont.path()[0] == owner.continuations[owner.guard_level - 1].path()[0]);
        } else if i + 1 < owner.guard_level {
            assert(p[0] == cont.path()[0]);
        }
        child.lemma_view_rec_top_index_va_bound(p, m, end);
        lemma_mul_inequality(
            C::TOP_LEVEL_INDEX_RANGE.start as int,
            pidx,
            page_size::<C>(C::NR_LEVELS) as int,
        );
    }
}

/// Every mapping in a user cursor lies in `[0, 2^47)`, specializing the
/// generic cursor bound with the user configuration's address range.
pub proof fn lemma_view_in_vaddr_range_user<'rcu>(
    owner: &CursorOwner<'rcu, crate::mm::vm_space::UserPtConfig>,
)
    requires
        owner.inv(),
    ensures
        forall|m: Mapping|
            #![auto]
            owner.view_mappings().contains(m) ==> {
                &&& 0 <= m.va_range.start
                &&& m.va_range.end <= page_table_managed_end_spec::<
                    crate::mm::vm_space::UserPtConfig,
                >()
            },
{
    lemma_view_in_vaddr_range(owner);
    lemma_vaddr_range_spec_user();
}

impl<'rcu, C: PageTableConfig> InvView for CursorOwner<'rcu, C> {
    proof fn view_preserves_inv(self) {
        self.view_non_overlapping();
        self.lemma_view_mapping_inv();
        lemma_view_in_vaddr_range::<C>(&self);
    }
}

impl<'rcu, C: PageTableConfig> CursorOwner<'rcu, C> {
    /// The cursor's view has non-overlapping mappings.
    pub proof fn view_non_overlapping(self)
        requires
            self.inv(),
        ensures
            self@.non_overlapping(),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        self.as_page_table_owner_view_non_overlapping();
    }
}

impl<'rcu, C: PageTableConfig> Inv for Cursor<'rcu, C> {
    open spec fn inv(self) -> bool {
        &&& 1 <= self.level <= self.guard_level
        &&& self.guard_level <= C::NR_LEVELS
        &&& self.va >= self.barrier_va.start
        &&& self.va % PAGE_SIZE == 0
        &&& self.barrier_va.start < self.barrier_va.end
        &&& self.barrier_va.start % PAGE_SIZE == 0
        &&& self.barrier_va.end % PAGE_SIZE == 0
        &&& is_valid_range_spec::<C>(self.barrier_va)
        &&& self.barrier_va.end + page_size::<C>(self.guard_level)
            <= page_table_coverage_end_spec::<C>()
        &&& self.barrier_va.end - self.barrier_va.start <= page_size::<C>(
            (self.guard_level + 1) as PagingLevel,
        )
    }
}

impl<'rcu, C: PageTableConfig> OwnerOf for Cursor<'rcu, C> {
    type Owner = CursorOwner<'rcu, C>;

    open spec fn wf(self, owner: Self::Owner) -> bool {
        &&& owner.va == self.va
        &&& owner.barrier_va == self.barrier_va
        &&& self.level == owner.level
        &&& owner.guard_level == self.guard_level
        &&& owner.locked_range().start <= self.barrier_va.start
        &&& self.barrier_va.end
            <= owner.locked_range().end
        // `path` holds lock guards only for levels in `[self.level,
        // self.guard_level]` (see the `Cursor.path` doc comment and
        // `locking.rs`: `lock_range` only locks the subtree rooted at
        // `guard_level`), the same levels as the ghost `continuations`.
        &&& self.level <= 4 <= C::NR_LEVELS ==> {
            &&& 4 <= self.guard_level ==> {
                &&& self.path[3] is Some
                &&& owner.continuations.contains_key(3)
                &&& owner.continuations[3].guard == self.path[3]->0
            }
            &&& 4 > self.guard_level ==> self.path[3] is None
        }
        &&& self.level <= 3 <= C::NR_LEVELS ==> {
            &&& 3 <= self.guard_level ==> {
                &&& self.path[2] is Some
                &&& owner.continuations.contains_key(2)
                &&& owner.continuations[2].guard == self.path[2]->0
            }
            &&& 3 > self.guard_level ==> self.path[2] is None
        }
        &&& self.level <= 2 <= C::NR_LEVELS ==> {
            &&& 2 <= self.guard_level ==> {
                &&& self.path[1] is Some
                &&& owner.continuations.contains_key(1)
                &&& owner.continuations[1].guard == self.path[1]->0
            }
            &&& 2 > self.guard_level ==> self.path[1] is None
        }
        &&& self.level == 1 <= C::NR_LEVELS ==> {
            // `1 <= self.guard_level` always holds (`inv` gives
            // `guard_level >= 1`), so this clause is equivalent to the
            // original level-1 case; the `None` branch is vacuous.
            &&& 1 <= self.guard_level ==> {
                &&& self.path[0] is Some
                &&& owner.continuations.contains_key(0)
                &&& owner.continuations[0].guard == self.path[0]->0
            }
            &&& 1 > self.guard_level ==> self.path[0] is None
        }
    }
}

} // verus!
