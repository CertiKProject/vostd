// SPDX-License-Identifier: MPL-2.0
//! Implementation of the locking protocol.
use vstd::prelude::*;
use vstd_extra::{array_ptr::*, ghost_tree::*, ownership::*};

use crate::specs::mm::{
    frame::meta_owners::{PtLockCell, PtLockPayload},
    frame::meta_region_owners::MetaRegionOwners,
    page_table::{
        node::{Guards, entry_owners::EntryOwner},
        page_table_coverage_end_spec,
    },
};

use crate::mm::frame::meta::mapping::meta_to_frame;
use crate::mm::{
    NR_ENTRIES, NR_LEVELS, PAGE_SIZE, Paddr, PagingConsts,
    frame::meta::{MetaSlot, REF_COUNT_MAX, REF_COUNT_UNIQUE, REF_COUNT_UNUSED},
    page_table::*,
};
use crate::specs::mm::page_table::node::owners::{
    lemma_count_where_raw, lemma_raw_decode, lock_key_wf,
};

use core::{marker::PhantomData, ops::Range, sync::atomic::Ordering};

use align_ext::AlignExt;

use crate::{
    mm::{
        Vaddr, nr_subpage_per_huge, paddr_to_vaddr,
        page_table::{
            ChildRef, PageTable, PageTableConfig, PageTableEntryTrait, PageTableGuard,
            PageTableNodeRef, PagingConstsTrait, PagingLevel, load_pte, page_size, pte_index,
        },
    },
    task::atomic_mode::InAtomicMode,
};
use vstd_extra::drop_tracking::{DropObligation, ManuallyDrop, TrackDrop};
use vstd_extra::resource::flat_tree::LockedValue;

verus! {

broadcast use group_ghost_tree_lemmas;

#[verus_spec(ret =>
    with Tracked(pt_own): Tracked<PageTableOwner<C>>,
        Ghost(root_guard): Ghost<PageTableGuard<'rcu, C>>,
        Tracked(regions): Tracked<&mut MetaRegionOwners>,
        Tracked(guards): Tracked<&mut Guards>
    requires
        pt.relates_owner(pt_own, *old(regions)),
        pt_own.0.value().node().relate_guard(root_guard),
        forall|i: int| 0 <= i < NR_ENTRIES ==> pt_own.0.has_child(i),
        va.start < va.end,
        Cursor::<C>::cursor_new_success_conditions(*va),
        // No node of the page table has a live guard.
        pt_own.0.subtree_satisfies(pt_own.0.value().path, node_unguarded::<C>(*old(guards))),
        old(guards).held.dom() == Set::<usize>::empty(),
    ensures
            final(regions).slots == old(regions).slots,
            final(regions).parentage == old(regions).parentage,
            forall|idx: int| #![trigger final(regions).slot_owners[idx]]
                old(regions).contains(idx) && old(regions).ref_count(idx) != REF_COUNT_UNUSED ==>
                    final(regions).slot_owners[idx] == old(regions).slot_owners[idx],
        ret.0.invariants(*ret.1, *final(regions), *final(guards)),
        (*ret.1).in_barrier_va(),
        ret.0.level == ret.0.guard_level,
        ret.0.va < ret.0.barrier_va.end,
        ret.0.va == va.start,
        ret.0.barrier_va == *va,
        (forall |i: int| #![trigger old(regions).slot_owners[i]]
            old(regions).contains(i)
            && old(regions).ref_count(i)
                != REF_COUNT_UNUSED
            ==> old(regions).ref_count(i) + 1
                < REF_COUNT_MAX)
        ==>
        (forall |i: int| #![trigger final(regions).slot_owners[i]]
            final(regions).contains(i)
            && final(regions).ref_count(i)
                != REF_COUNT_UNUSED
            ==> final(regions).ref_count(i) + 1
                < REF_COUNT_MAX),
        // Locking only allocates page-table nodes from UNUSED slots, so any
        // slot that was already in use keeps its paths_in_pt intact.
        forall|idx: int| #![trigger final(regions).slot_owners[idx].paths_in_pt]
            old(regions).contains(idx) && old(regions).ref_count(idx)
                != REF_COUNT_UNUSED
            ==> final(regions).slot_owners[idx].paths_in_pt
                    == old(regions).slot_owners[idx].paths_in_pt,
        forall|idx: int| #![trigger final(regions).slot_owners[idx]]
            old(regions).contains(idx)
            && old(regions).ref_count(idx)
                != REF_COUNT_UNUSED
            ==> final(regions).ref_count(idx)
                    == old(regions).ref_count(idx)
                && final(regions).slot_owners[idx].usage
                    == old(regions).slot_owners[idx].usage,
        forall|idx: int| #![trigger final(regions).slot_owners[idx].ref_count()]
            final(regions).ref_count(idx)
                >= REF_COUNT_MAX
            ==> old(regions).ref_count(idx)
                    == final(regions).ref_count(idx),
        forall|idx: int| #![trigger old(regions).slot_owners[idx].ref_count()]
            old(regions).ref_count(idx)
                >= REF_COUNT_MAX
            ==> final(regions).ref_count(idx)
                    == old(regions).ref_count(idx),
        // Frames that were item_not_mapped before remain so after locking.
        forall|item: C::Item| #![trigger CursorMut::<C>::item_not_mapped(item, *old(regions))]
            CursorMut::<C>::item_not_mapped(item, *old(regions)) ==>
            CursorMut::<C>::item_not_mapped(item, *final(regions)),
)]
#[verifier::spinoff_prover]
#[verifier::exec_allows_no_decreases_clause]
pub fn lock_range<'rcu, C: PageTableConfig>(
    pt: &'rcu PageTable<C>,
    guard: &'rcu dyn InAtomicMode,
    va: &Range<Vaddr>,
) -> (Cursor<'rcu, C>, Tracked<CursorOwner<'rcu, C>>) {
    proof {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        lemma_pte_index_bound::<C>(va.start, C::NR_LEVELS);
        assert forall|i: int| 0 <= i < NR_ENTRIES implies (
        #[trigger] pt_own.0.children()[i]) is Some by {
            assert(pt_own.0.has_child(i));
        };
    }

    let tracked mut cursor_own: CursorOwner<'rcu, C> = CursorOwner::tracked_new(
        pt_own.0,
        *va,
        root_guard,
    );

    // Retry if the candidate subtree became stray before we acquired its lock.
    let mut subtree_root = None;
    #[verus_spec(
        invariant
            cursor_own.va == va.start,
            cursor_own.barrier_va == *va,
            Cursor::<C>::cursor_new_success_conditions(*va),
            pt_own.0.subtree_satisfies(pt_own.0.value().path, node_unguarded::<C>(*old(guards))),
            old(guards).held.dom() == Set::<usize>::empty(),
            regions.slots == old(regions).slots,
            regions.parentage == old(regions).parentage,
            forall|idx: int| #![trigger regions.slot_owners[idx]]
                old(regions).contains(idx) && old(regions).ref_count(idx) != REF_COUNT_UNUSED ==>
                    regions.slot_owners[idx] == old(regions).slot_owners[idx],
            forall|idx: int| #![trigger regions.slot_owners[idx].ref_count()]
                regions.ref_count(idx) >= REF_COUNT_MAX ==>
                    old(regions).ref_count(idx) == regions.ref_count(idx),
            forall|idx: int| #![trigger old(regions).slot_owners[idx].ref_count()]
                old(regions).ref_count(idx) >= REF_COUNT_MAX ==>
                    regions.ref_count(idx) == old(regions).ref_count(idx),
            forall|item: C::Item| #![trigger CursorMut::<C>::item_not_mapped(item, *old(regions))]
                CursorMut::<C>::item_not_mapped(item, *old(regions)) ==>
                    CursorMut::<C>::item_not_mapped(item, *regions),
            subtree_root is None ==> {
                &&& *regions == *old(regions)
                &&& cursor_own.level == C::NR_LEVELS
                &&& cursor_own.continuations.dom().contains(C::NR_LEVELS - 1)
                &&& cursor_own.continuations[C::NR_LEVELS - 1].all_some()
                &&& cursor_own.continuations[C::NR_LEVELS - 1].level() == C::NR_LEVELS
                &&& cursor_own.continuations[C::NR_LEVELS - 1].as_subtree() == pt_own.0
                &&& cursor_own.continuations[C::NR_LEVELS - 1].path() == pt_own.0.value().path
                &&& *guards == *old(guards)
                &&& cursor_own.cells == Map::<usize, PtLockCell>::empty()
            },
            subtree_root is Some ==> {
                &&& va.end - va.start <= page_size::<C>((cursor_own.level + 1) as PagingLevel)
                &&& nat_align_down(va.start as nat, page_size::<C>((cursor_own.level + 1) as PagingLevel) as nat)
                    + page_size::<C>((cursor_own.level + 1) as PagingLevel) >= va.end
                &&& regions.inv()
                &&& 1 <= cursor_own.level <= C::NR_LEVELS
                &&& cursor_own.continuations.dom().contains(cursor_own.level - 1)
                &&& cursor_own.continuations[cursor_own.level - 1].inv()
                &&& cursor_own.continuations[cursor_own.level - 1].level() == cursor_own.level
                &&& (C::HIGHEST_TRANSLATION_LEVEL < C::NR_LEVELS
                    && page_table_coverage_end_spec::<C>()
                        - page_size::<C>(C::NR_LEVELS) <= va.start
                    && va.end < page_table_coverage_end_spec::<C>())
                    ==> cursor_own.level < C::NR_LEVELS
                &&& cursor_own.continuations[cursor_own.level - 1].guard == subtree_root->0
                &&& cursor_own.continuations[cursor_own.level - 1].entry_own.is_node()
                &&& cursor_own.continuations[cursor_own.level - 1].entry_own.inv()
                &&& cursor_own.continuations[cursor_own.level - 1].entry_own.node().relate_guard(
                    cursor_own.continuations[cursor_own.level - 1].guard,
                )
                &&& cursor_own.continuations[cursor_own.level - 1].entry_own.metaregion_sound(
                    *regions,
                )
                &&& guards.lock_held(
                    cursor_own.continuations[cursor_own.level - 1]
                        .entry_own.node().slot_vaddr(),
                )
                &&& guards.cells_wf(cursor_own.cells)
                &&& guards.held.dom() == set![
                    cursor_own.continuations[cursor_own.level - 1]
                        .entry_own.node().slot_vaddr()]
                &&& locked_subtree_ready(
                    cursor_own.continuations[cursor_own.level - 1],
                    *va,
                    *regions,
                    *guards,
                )
            },
    )]
    while subtree_root.is_none() {
        #[verus_spec(with Tracked(&mut cursor_own), Tracked(regions), Tracked(guards))]
        let candidate = try_traverse_and_lock_subtree_root(pt, guard, va);
        if let Some(candidate_root) = candidate {
            subtree_root = Some(candidate_root);
        }
    }
    let mut subtree_root = subtree_root.unwrap();

    // Once we have locked the sub-tree that is not stray, we won't read any
    // stray nodes in the following traversal since we must lock before reading.
    let tracked mut cont = cursor_own.continuations.tracked_remove(cursor_own.level - 1);
    let ghost cont_slot_idx = cont.entry_own.tracked_borrow_node().slot_index;
    proof {
        assert(cont.entry_own.metaregion_sound(*regions));
        assert(regions.contains(cont_slot_idx));
    }
    #[verus_spec(with Tracked(Some(regions.tracked_borrow_slot_owner(subtree_root.inner.start_paddr_spec()).metadata_perm.tracked_borrow())))]
    let guard_level = subtree_root.level();
    proof {
        cursor_own.guard_level = guard_level;
    }
    proof {
        let top = C::NR_LEVELS;
        let body_end = page_table_coverage_end_spec::<C>();
        if va.end + page_size::<C>(top) <= body_end {
            lemma_page_size_monotone::<C>(guard_level, top);
        } else {
            lemma_page_size_is_pow2_pte_index_bit_offset::<C>((top - 1) as PagingLevel);
            assert(va.end < body_end);
            assert(guard_level < top);
            lemma_page_size_monotone::<C>(guard_level, (top - 1) as PagingLevel);
        }
        assert(va.end + page_size::<C>(guard_level) <= body_end);
    }
    let cur_node_va = va.start.align_down(page_size::<C>(guard_level + 1));
    proof {
        cursor_own.prefix = cur_node_va;
    }

    let ghost cont0 = cont;
    let ghost mut pruned0 = cont0.as_subtree();
    let tracked mut locked_subtree = OwnerSubtree::<C>::tracked_new(
        cont.entry_own,
        cont.tree_level,
        cont.children,
    );
    proof {
        use crate::specs::mm::page_table::cursor::page_size_lemmas::*;
        assert(locked_subtree == cont0.as_subtree());
        cont0.as_page_table_owner_pt_inv();
        assert(1 <= guard_level <= C::NR_LEVELS);
        assert(cur_node_va <= va.start);
        assert(va.end <= cur_node_va + page_size::<C>((guard_level + 1) as PagingLevel));
        assert(cur_node_va % page_size::<C>((guard_level + 1) as PagingLevel) == 0);
        assert(va.end + page_size::<C>(guard_level) <= usize::MAX + 1) by {
            crate::specs::arch::lemma_arch_specific_consts_properties::<C>();
            crate::specs::mm::page_table::vaddr_range_proofs::lemma_leading_bits_properties::<C>();
            lemma_page_size_is_pow2_pte_index_bit_offset::<C>((C::NR_LEVELS + 1) as PagingLevel);
            lemma_page_size_is_pow2_pte_index_bit_offset::<C>(guard_level);
            lemma_page_size_spec_values::<C>();
            vstd::arithmetic::power2::lemma2_to64();
            vstd::arithmetic::power2::lemma2_to64_rest();
            assert(page_size::<C>(guard_level) == page_size::<C>(guard_level));
            assert(page_table_coverage_end_spec::<C>() <= usize::MAX + 1);
        }
        assert(dfs_range_ok::<C>(guard_level, cur_node_va, *va));
    }
    proof {
        // The root's cell, which `try_traverse_and_lock_subtree_root` put in
        // the cursor, agrees with the root.
        let tracked node = locked_subtree.tracked_borrow_value().tracked_borrow_node();
        node.lemma_held_cell(*guards, cursor_own.cells);
        node.tracked_lemma_holds(cursor_own.cells.tracked_borrow(node.slot_vaddr()));
        assert(cur_node_va == nat_align_down(
            va.start as nat,
            page_size::<C>((guard_level + 1) as PagingLevel) as nat,
        ) as Vaddr);
    }
    #[verus_spec(with Tracked(&locked_subtree), Tracked(&mut cursor_own.cells), Tracked(guards), Tracked(regions))]
    dfs_acquire_lock(guard, &mut subtree_root, cur_node_va, va.clone());

    proof {
        // The cursor keeps only the nodes in its range: another cursor may
        // lock the others.
        assert(locked_subtree.inv()) by {
            cont0.as_page_table_owner_pt_inv();
        }
        let ghost depth = (INC_LEVELS - locked_subtree.level()) as nat;
        let tracked pruned = tracked_prune_to_range(
            locked_subtree,
            cur_node_va as int,
            va.start as int,
            va.end as int,
            depth,
        );
        pruned0 = pruned;
        let tracked (entry_own, children) = pruned.tracked_into_parts();
        cont.entry_own = entry_own;
        cont.children = children;
        // The cursor keeps only the guard node: the traversal's ancestors
        // are not locked, so they are not the cursor's.
        cursor_own.continuations = Map::tracked_empty();
        cursor_own.continuations.tracked_insert(cursor_own.level - 1, cont);
    }

    let mut path = [None, None, None, None];
    path[guard_level as usize - 1] = Some(subtree_root);

    let res = (
        Cursor::<'rcu, C> {
            path,
            rcu_guard: guard,
            level: guard_level,
            guard_level,
            va: va.start,
            barrier_va: va.clone(),
            _phantom: PhantomData,
        },
        Tracked(cursor_own),
    );

    // TODO: the details of the locking mechanism being admitted here
    // are superseded by the CortenMM version. They should be merged, first
    // at the spec level, then the code.
    proof {
        assert(res.1.va == res.0.va);
        assert(res.1.barrier_va == res.0.barrier_va);
        assert(res.1.in_barrier_va());
        assert(res.0.inv());
        assert(res.1.level == res.0.level);
        assert(res.1.locked_range().start <= res.0.barrier_va.start);
        assert(res.0.barrier_va.end <= res.1.locked_range().end);
        assume(res.0.invariants(*res.1, *regions, *guards) && res.0.level == res.0.guard_level
            && res.0.va < res.0.barrier_va.end);
        assume((forall|i: int|
            #![trigger old(regions).slot_owners[i]]
            old(regions).contains(i) && old(regions).ref_count(i) != REF_COUNT_UNUSED ==> old(
                regions,
            ).ref_count(i) + 1 < REF_COUNT_MAX) ==> (forall|i: int|
            #![trigger regions.slot_owners[i]]
            regions.contains(i) && regions.ref_count(i) != REF_COUNT_UNUSED ==> regions.ref_count(i)
                + 1 < REF_COUNT_MAX));
        // The cursor's view is what the guard subtree that the traversal
        // locked maps in the barrier range.
        //
        // This does not relate the view to `pt_own`'s: the traversal is
        // trusted, and does not say that the guard subtree is `pt_own`'s.
        // Since another cursor may change the rest of the table while this
        // one holds its locks, the relation belongs with a concurrent
        // specification of the traversal, not with an assumption here.
        lemma_locked_cursor_view(
            res.1@,
            cont0,
            pruned0,
            (INC_LEVELS - cont0.tree_level) as nat,
        );
    }
    res
}

/// The view of a cursor that [`lock_range`] creates: what the guard subtree
/// it locked (`cont0`, as the traversal returned it) maps in the barrier
/// range. The cursor's mappings are some of the subtree's, including every
/// one that overlaps the range.
#[verifier::spinoff_prover]
proof fn lemma_locked_cursor_view<'rcu, C: PageTableConfig>(
    owner: CursorOwner<'rcu, C>,
    cont0: CursorContinuation<'rcu, C>,
    pruned: OwnerSubtree<C>,
    depth: nat,
)
    requires
        owner.inv(),
        owner.level == owner.guard_level,
        cont0.inv(),
        pt_pruned(
            cont0.as_subtree(),
            pruned,
            owner.prefix as int,
            owner.barrier_va.start as int,
            owner.barrier_va.end as int,
            depth,
        ),
        owner.continuations[owner.guard_level - 1].entry_own == pruned.value(),
        owner.continuations[owner.guard_level - 1].children == pruned.children(),
    ensures
        ({
            let v = cont0.as_page_table_owner().view_rec(cont0.path());
            &&& owner.view_mappings().subset_of(v)
            &&& forall|m: crate::specs::mm::page_table::Mapping|
                #[trigger] v.contains(m) && owner.barrier_va.start < m.va_range.end
                    && m.va_range.start < owner.barrier_va.end ==> owner.view_mappings().contains(m)
        }),
{
    C::lemma_paging_consts_properties();
    C::lemma_page_table_config_constant_properties();
    let g = owner.guard_level;
    let cont = owner.continuations[g - 1];
    let path = cont0.path();
    let t = cont0.as_subtree();
    OwnerSubtree::<C>::lemma_new_properties(cont0.entry_own, cont0.tree_level, cont0.children);
    owner.lemma_inv_continuation(g - 1);
    lemma_guard_node_vaddr(owner);
    cont0.as_page_table_owner_pt_inv();
    assert(cont.path() == path);
    // The pruned subtree's view is the cursor's.
    let n = PageTableOwner(pruned);
    assert(n.view_rec(path) == cont.view_mappings()) by {
        assert(n.view_rec_node_children(path) =~= cont.children.map(
            |i, child: Option<OwnerSubtree<C>>|
                if child is Some {
                    PageTableOwner(child->0).view_rec(cont.path().push_tail(i))
                } else {
                    Set::empty()
                },
        ));
    }
    assert forall|m: crate::specs::mm::page_table::Mapping|
        owner.view_mappings().contains(m) <==> #[trigger] cont.view_mappings().contains(m) by {
        owner.lemma_view_mappings_contains();
        if cont.view_mappings().contains(m) {
            owner.lemma_view_mappings_intro(m, g - 1);
        }
    }
    assert(pt_view_pruned(t, pruned, owner.prefix as int, owner.barrier_va.start as int, owner.barrier_va.end as int));
}

/// The part of the cursor's range within its guard node stays clear of
/// borrowed (shared) entries: [`lock_range`] never locks the kernel half that a
/// user page table borrows.
pub open spec fn guard_range_unborrowed<'rcu, C: PageTableConfig>(
    owner: CursorOwner<'rcu, C>,
) -> bool {
    let g = owner.guard_level;
    let cont = owner.continuations[g - 1];
    let idx = idx_range_spec::<C>(g, owner.prefix, owner.barrier_va.start, owner.barrier_va.end);
    forall|i: int|
        0 <= i < NR_ENTRIES && (#[trigger] cont.children[i]) is Some && idx.0 <= i < idx.1
            ==> !cont.children[i]->0.value().is_borrowed()
}

/// Releases the locks the cursor holds.
///
/// Upstream, this is the cursor's `Drop`. Verus does not verify `Drop`, so it
/// is an explicit function here, as [`PageTableGuard::unlock`] is.
///
/// # Verified Properties
/// ## Preconditions
/// - The cursor's invariants hold, it is not above its guard level, and its
///   range stays clear of borrowed entries ([`guard_range_unborrowed`]).
/// ## Postconditions
/// - The cursor is back at its guard level, and the guard node and every
///   page-table node below it that overlaps the cursor's range have returned
///   their cells to their locks ([`dfs_unlocked_below`]). Only cells of nodes
///   in the guard node's subtree are released.
/// - No guard is created; the cursor's guards are all consumed.
/// ## Implementation
/// Upstream forgets the guards of the levels below the guard node top-down,
/// then releases the guard node's subtree. Here the cursor pops up to the
/// guard level, which forgets the same guards bottom-up (forgetting a guard
/// has no runtime effect) and puts the cursor's ghost state back together.
#[verus_spec(
    with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
        Tracked(regions): Tracked<&mut MetaRegionOwners>,
        Tracked(guards): Tracked<&mut Guards>
    requires
        old(cursor).invariants(*old(owner), *old(regions), *old(guards)),
        old(cursor).level <= old(cursor).guard_level,
        guard_range_unborrowed(*old(owner)),
    ensures
        final(owner).level == final(owner).guard_level,
        final(owner).guard_level == old(owner).guard_level,
        final(owner).barrier_va == old(owner).barrier_va,
        final(owner).prefix == old(owner).prefix,
        final(guards).cells_wf(final(owner).cells),
        ({
            let t = final(owner).continuations[final(owner).guard_level - 1].as_subtree();
            &&& !final(owner).cells.contains_key(t.value().node().slot_vaddr())
            &&& dfs_unlocked_below(
                t,
                final(owner).cells,
                final(owner).prefix as int,
                final(owner).barrier_va.start as int,
                final(owner).barrier_va.end as int,
                (INC_LEVELS - t.level()) as nat,
            )
            &&& forall|a: usize|
                #[trigger] old(owner).cells.contains_key(a) && !final(owner).cells.contains_key(a)
                    ==> addr_under::<C>(*old(regions), a, t.value().path)
        }),
        forall|a: usize|
            #[trigger] final(owner).cells.contains_key(a) ==> old(owner).cells.contains_key(a)
                && final(owner).cells[a] == old(owner).cells[a],
        forall|a: usize| #[trigger] final(guards).lock_held(a) ==> old(guards).lock_held(a),
        final(regions).inv(),
        final(regions).slot_owners == old(regions).slot_owners,
        final(regions).slots == old(regions).slots,
        final(regions).parentage == old(regions).parentage,
)]
// TODO: This body verifies, but it is marked `external_body` because it does
// not match upstream exactly: upstream forgets the path guards top-down, in a
// loop over all of `cursor.path` below the guard level, and leaves
// `cursor.level` unchanged, while this pops level by level (bottom-up, with
// `pop_level`, which also updates `cursor.level`). Redo it with upstream's
// loop, reassembling the ghost state to the guard level first, and remove
// `external_body`.
#[verifier::external_body]
#[verifier::spinoff_prover]
pub fn unlock_range<'rcu, C: PageTableConfig>(cursor: &mut Cursor<'rcu, C>) {
    let ghost cursor0 = *cursor;
    let rcu_guard = cursor.rcu_guard;
    while cursor.level < cursor.guard_level
        invariant
            cursor.invariants(*owner, *regions, *guards),
            cursor.level <= cursor.guard_level,
            cursor.guard_level == cursor0.guard_level,
            cursor.barrier_va == cursor0.barrier_va,
            owner.guard_level == old(owner).guard_level,
            owner.prefix == old(owner).prefix,
            owner.barrier_va == old(owner).barrier_va,
            owner.cells == old(owner).cells,
            guards.held == old(guards).held,
            forall|a: usize| #[trigger] guards.lock_held(a) ==> old(guards).lock_held(a),
            *regions == *old(regions),
            guard_range_unborrowed(*owner),
        decreases cursor.guard_level - cursor.level,
    {
        let ghost owner_pre = *owner;
        #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
        cursor.pop_level();
        proof {
            // Only the last pop changes the guard node's continuation, putting
            // a node back at its index; a node is not borrowed.
            assert(guard_range_unborrowed(*owner)) by {
                let g = owner.guard_level;
                if owner_pre.level < g - 1 {
                    assert(owner.continuations[g - 1] == owner_pre.continuations[g - 1]);
                }
            }
        }
    }

    let ghost g = cursor.guard_level;
    let ghost guards0 = *guards;
    let ghost regions0 = *regions;
    let ghost cells0 = owner.cells;
    proof {
        C::lemma_paging_consts_properties();
        owner.lemma_cur_node_locked(*guards);
        owner.lemma_locked_range_span();
        owner.lemma_cont_entry_metaregion_at(*regions, g - 1);
        owner.lemma_inv_continuation(g - 1);
        lemma_guard_node_vaddr(*owner);
    }
    let tracked mut gcont = owner.continuations.tracked_remove(g - 1);
    let ghost gcont0 = gcont;
    let guard_node = cursor.path[cursor.guard_level as usize - 1].take().unwrap();
    let cur_node_va = cursor.barrier_va.start.align_down(page_size::<C>(cursor.guard_level + 1));
    let tracked t = OwnerSubtree::<C>::tracked_new(
        gcont.entry_own,
        gcont.tree_level,
        gcont.children,
    );
    proof_decl! {
        let tracked obl = guard_node.tracked_redeem(guards);
    }
    proof {
        let root = t.value();
        let path = root.path;
        assert(t == gcont0.as_subtree());
        gcont0.as_page_table_owner_pt_inv();
        // The subtree is sound: its root, and the children the cursor holds.
        let f_sound = PageTableOwner::<C>::metaregion_sound_pred(regions0);
        assert(gcont0.map_children(f_sound));
        reveal(CursorContinuation::map_children);
        assert(t.subtree_satisfies(path, f_sound));
        // The range is the guard node's.
        assert(cur_node_va == owner.prefix) by {
            let ps = page_size::<C>((g + 1) as PagingLevel) as int;
            assert(page_size::<C>((g + 1) as PagingLevel) == page_size::<C>(
                (g + 1) as PagingLevel,
            ));
            let p = owner.prefix as int;
            let r = cur_node_va as int;
            assert((owner.prefix as nat) % (ps as nat) == 0);
            assert(r >= p);
            assert(r < p + ps);
            assert(r % ps == 0);
            use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
            use vstd::arithmetic::mul::{
                lemma_mul_inequality,
                lemma_mul_strict_inequality,
                lemma_mul_is_distributive_add_other_way,
            };
            let q = r / ps;
            let qp = p / ps;
            lemma_fundamental_div_mod(r, ps);
            lemma_fundamental_div_mod(p, ps);
            assert(r == ps * q);
            assert(p == ps * qp);
            if q > qp {
                lemma_mul_inequality(qp + 1, q, ps);
                lemma_mul_is_distributive_add_other_way(ps, qp, 1);
            } else if q < qp {
                lemma_mul_strict_inequality(q, qp, ps);
            }
        }
        assert(dfs_range_ok::<C>(g, cur_node_va, cursor.barrier_va)) by {
            crate::specs::arch::lemma_arch_specific_consts_properties::<C>();
            crate::specs::mm::page_table::vaddr_range_proofs::lemma_leading_bits_properties::<C>();
            lemma_page_size_is_pow2_pte_index_bit_offset::<C>((C::NR_LEVELS + 1) as PagingLevel);
            lemma_page_size_is_pow2_pte_index_bit_offset::<C>(g);
            lemma_page_size_spec_values::<C>();
            vstd::arithmetic::power2::lemma2_to64();
            vstd::arithmetic::power2::lemma2_to64_rest();
            assert(page_size::<C>(g) == page_size::<C>(g));
            assert(page_table_coverage_end_spec::<C>() <= usize::MAX + 1);
        }
        // The cursor holds the cells of the nodes in its range.
        let f_unlocked = CursorOwner::<'rcu, C>::node_unlocked(guards0, cursor.barrier_va);
        assert(gcont0.map_children(f_unlocked));
        lemma_pt_complete_in_range_from_complete(
            t,
            cur_node_va as int,
            cursor.barrier_va.start as int,
            cursor.barrier_va.end as int,
            (INC_LEVELS - t.level()) as nat,
        );
        lemma_held_below_from_unlocked(
            t,
            path,
            guards0,
            cells0,
            cursor.barrier_va,
            cur_node_va,
            cursor.barrier_va,
        );
        // No node below the guard node has a guard.
        assert forall|i: int| 0 <= i < NR_ENTRIES && #[trigger] t.has_child(i) implies t.child(
            i,
        ).subtree_satisfies(path.push_tail(i), node_no_guard::<C>(*guards)) by {
            gcont0.lemma_inv_children_unroll(i);
            t.child(i).lemma_subtree_satisfies_implies(
                path.push_tail(i),
                f_unlocked,
                node_no_guard::<C>(*guards),
            );
        }
        // The range stays clear of borrowed entries.
        assert forall|i: int| 0 <= i < NR_ENTRIES implies !(#[trigger] t.child(
            i,
        )).value().is_borrowed() || !(idx_range_spec::<C>(
            g,
            cur_node_va,
            cursor.barrier_va.start,
            cursor.barrier_va.end,
        ).0 <= i < idx_range_spec::<C>(
            g,
            cur_node_va,
            cursor.barrier_va.start,
            cursor.barrier_va.end,
        ).1) by {
            assert(gcont0.children[i] is Some);
        }
    }
    // SAFETY: A cursor maintains that its corresponding sub-tree is locked.
    unsafe {
        #[verus_spec(with Tracked(&t), Tracked(&mut owner.cells), Tracked(guards), Tracked(regions), Tracked(obl))]
        dfs_release_lock(rcu_guard, guard_node, cur_node_va, cursor.barrier_va.clone())
    };
    proof {
        let tracked (entry_own, children) = t.tracked_into_parts();
        gcont.entry_own = entry_own;
        gcont.children = children;
        assert(gcont == gcont0);
        owner.continuations.tracked_insert(g - 1, gcont);
        assert(owner.continuations[g - 1].as_subtree() == t);
        assert forall|a: usize| #[trigger] guards.lock_held(a) implies old(guards).lock_held(a) by {
            assert(guards0.lock_held(a));
        }
    }
}

/// What [`try_traverse_and_lock_subtree_root`] guarantees about the subtree
/// it locked, beyond the continuation invariant: the facts
/// [`dfs_acquire_lock`] needs.
pub open spec fn locked_subtree_ready<'rcu, C: PageTableConfig>(
    cont: CursorContinuation<'rcu, C>,
    va: Range<Vaddr>,
    regions: MetaRegionOwners,
    guards: Guards,
) -> bool {
    let t = cont.as_subtree();
    let level = cont.entry_own.node().level();
    let ps_up = page_size::<C>((level + 1) as PagingLevel);
    let node_va = nat_align_down(va.start as nat, ps_up as nat) as Vaddr;
    &&& cont.all_some()
    // Every slot below the root that covers part of the range is here. (The
    // traversal reads the whole table, so it has the rest too, but the
    // cursor only keeps its range.)
    &&& pt_complete_in_range(
        t,
        node_va as int,
        va.start as int,
        va.end as int,
        (INC_LEVELS - t.level()) as nat,
    )
    // The root's lock cell is held: it was just locked.
    &&& cont.entry_own.node().held_in(guards)
    &&& PageTableOwner(t).metaregion_sound(regions)
    &&& children_unguarded(t, guards)
    &&& 1 <= level <= C::NR_LEVELS
    // The locked node covers the range.
    &&& va.end <= node_va
        + ps_up
    // The range stays clear of borrowed (shared) entries.
    &&& forall|i: int|
        0 <= i < NR_ENTRIES ==> !(#[trigger] t.child(i)).value().is_borrowed() || !(
        idx_range_spec::<C>(level, node_va, va.start, va.end).0 <= i < idx_range_spec::<C>(
            level,
            node_va,
            va.start,
            va.end,
        ).1)
}

/// Finds and locks an intermediate page table node that covers the range.
///
/// If that node (or any of its ancestors) does not exist, we need to lock
/// the parent and create it. After the creation the lock of the parent will
/// be released and the new node will be locked.
///
/// If this function founds that a locked node is stray (because of racing with
/// page table recycling), it will return `None`. The caller should retry in
/// this case to lock the proper node.
#[verus_spec(r =>
    with Tracked(cursor_own): Tracked<&mut CursorOwner<'rcu, C>>,
        Tracked(regions): Tracked<&mut MetaRegionOwners>,
        Tracked(guards): Tracked<&mut Guards>
    requires
        old(cursor_own).level == C::NR_LEVELS,
        old(cursor_own).continuations.dom().contains(C::NR_LEVELS - 1),
        old(cursor_own).continuations[C::NR_LEVELS - 1].all_some(),
        old(cursor_own).continuations[C::NR_LEVELS - 1].level() == C::NR_LEVELS,
        old(cursor_own).va == va.start,
        old(cursor_own).barrier_va == *va,
        Cursor::<C>::cursor_new_success_conditions(*va),
        // No node of the page table has a live guard.
        old(cursor_own).continuations[C::NR_LEVELS - 1].as_subtree().subtree_satisfies(
            old(cursor_own).continuations[C::NR_LEVELS - 1].path(),
            node_unguarded::<C>(*old(guards)),
        ),
        old(guards).held.dom() == Set::<usize>::empty(),
        old(cursor_own).cells == Map::<usize, PtLockCell>::empty(),
    ensures
            final(regions).slots == old(regions).slots,
            final(regions).parentage == old(regions).parentage,
            forall|idx: int| #![trigger final(regions).slot_owners[idx]]
                old(regions).contains(idx) && old(regions).ref_count(idx) != REF_COUNT_UNUSED ==>
                    final(regions).slot_owners[idx] == old(regions).slot_owners[idx],
        // The subtree root's lock cell is the only one held, by the cursor.
        r is Some ==> final(guards).cells_wf(final(cursor_own).cells),
        r is Some ==> final(guards).held.dom() == set![
            final(cursor_own).continuations[final(cursor_own).level - 1]
                .entry_own.node().slot_vaddr()],
        r is None ==> {
            &&& *final(cursor_own) == *old(cursor_own)
            &&& *final(regions) == *old(regions)
            &&& *final(guards) == *old(guards)
        },
        r is Some ==> {
            &&& va.end - va.start <= page_size::<C>((final(cursor_own).level + 1) as PagingLevel)
            &&& nat_align_down(va.start as nat, page_size::<C>((final(cursor_own).level + 1) as PagingLevel) as nat)
                + page_size::<C>((final(cursor_own).level + 1) as PagingLevel) >= va.end
            &&& final(cursor_own).va == old(cursor_own).va
            &&& final(cursor_own).barrier_va == old(cursor_own).barrier_va
            &&& final(cursor_own).prefix == old(cursor_own).prefix
            &&& final(cursor_own).view_mappings() == old(cursor_own).view_mappings()
            &&& 1 <= final(cursor_own).level <= C::NR_LEVELS
            &&& final(cursor_own).continuations.dom().contains(final(cursor_own).level - 1)
            &&& final(cursor_own).continuations[final(cursor_own).level - 1].inv()
            &&& final(cursor_own).continuations[final(cursor_own).level - 1].level() == final(cursor_own).level
            // Above the highest leaf level, a single-slot request must descend.
            &&& (C::HIGHEST_TRANSLATION_LEVEL < C::NR_LEVELS
                && page_table_coverage_end_spec::<C>()
                    - page_size::<C>(C::NR_LEVELS) <= va.start
                && va.end < page_table_coverage_end_spec::<C>())
                ==> final(cursor_own).level < C::NR_LEVELS
            &&& final(cursor_own).continuations[final(cursor_own).level - 1].guard == r->0
        },
        // The subtree root's entry_own is a valid node with matching guard.
        r is Some ==> {
            let cont = final(cursor_own).continuations[final(cursor_own).level - 1];
            &&& cont.entry_own.is_node()
            &&& cont.entry_own.inv()
            &&& cont.entry_own.node().relate_guard(cont.guard)
            &&& cont.entry_own.metaregion_sound(*final(regions))
        },
        // The subtree root is lock_held in guards.
        r is Some ==> final(guards).lock_held(
            final(cursor_own).continuations[final(cursor_own).level - 1]
                .entry_own.node().slot_vaddr()),
        r is Some ==> locked_subtree_ready(
            final(cursor_own).continuations[final(cursor_own).level - 1],
            *va,
            *final(regions),
            *final(guards),
        ),
        // regions invariant preserved
        final(regions).inv(),
        // Locking only allocates fresh page-table nodes from UNUSED slots;
        // it does not mutate any slot that was already in use.
        forall|idx: int| #![trigger final(regions).slot_owners[idx].paths_in_pt]
            old(regions).contains(idx) && old(regions).ref_count(idx)
                != REF_COUNT_UNUSED
            ==> final(regions).slot_owners[idx].paths_in_pt
                    == old(regions).slot_owners[idx].paths_in_pt,
        // For *in-use* slots (non-UNUSED refcount), the refcount value and
        // usage are exactly preserved — locking only allocates fresh PT
        // nodes from UNUSED slots; it never mutates a slot already in use.
        forall|idx: int| #![trigger final(regions).slot_owners[idx]]
            old(regions).contains(idx)
            && old(regions).ref_count(idx)
                != REF_COUNT_UNUSED
            ==> final(regions).ref_count(idx)
                    == old(regions).ref_count(idx)
                && final(regions).slot_owners[idx].usage
                    == old(regions).slot_owners[idx].usage,
        // Saturated-slot bridge (bidirectional): a slot is at
        // `>= REF_COUNT_MAX` before iff after, with the same value.
        // Fresh PT-node allocations start at rc=1 (well below
        // `REF_COUNT_MAX = i64::MAX as u64`); locking doesn't touch
        // already-saturated slots. Used by `KVirtArea::query` to bridge
        // the inner `Cursor::query`'s per-specific-slot saturation
        // condition back to the caller's `*old(regions)` snapshot.
        forall|idx: int| #![trigger final(regions).slot_owners[idx].ref_count()]
            final(regions).ref_count(idx)
                >= REF_COUNT_MAX
            ==> old(regions).ref_count(idx)
                    == final(regions).ref_count(idx),
        forall|idx: int| #![trigger old(regions).slot_owners[idx].ref_count()]
            old(regions).ref_count(idx)
                >= REF_COUNT_MAX
            ==> final(regions).ref_count(idx)
                    == old(regions).ref_count(idx),
        // Therefore any frame that was `item_not_mapped` (its paths_in_pt was
        // empty, hence ref_count` might be UNUSED-or-non-UNUSED) stays so:
        // the paddr range's slots either had non-UNUSED ref_count (preserved
        // per above) or UNUSED ref_count (and freshly-allocated PT nodes go
        // into OTHER slot indices, so frame paddrs' paths_in_pt stays empty).
        forall|item: C::Item| #![trigger CursorMut::<C>::item_not_mapped(item, *old(regions))]
            CursorMut::<C>::item_not_mapped(item, *old(regions)) ==>
            CursorMut::<C>::item_not_mapped(item, *final(regions)),
)]
#[verifier::external_body]
fn try_traverse_and_lock_subtree_root<'rcu, C: PageTableConfig>(
    pt: &PageTable<C>,
    guard: &'rcu dyn InAtomicMode,
    va: &Range<Vaddr>,
) -> Option<PageTableGuard<'rcu, C>> {
    let mut cur_node_guard: Option<PageTableGuard<'rcu, C>> = None;

    let mut cur_pt_addr = pt.root.start_paddr();

    for cur_level in (1..=C::NR_LEVELS).rev() {
        let start_idx = pte_index::<C>(va.start, cur_level);
        let level_too_high = {
            let end_idx = pte_index::<C>(va.end - 1, cur_level);
            cur_level > 1 && start_idx == end_idx
        };
        if !level_too_high {
            break;
        }
        let cur_pt_ptr = ArrayPtr::<C::E, NR_ENTRIES>::from_addr(paddr_to_vaddr(cur_pt_addr));
        // SAFETY:
        //  - The page table node is alive because (1) the root node is alive and
        //    (2) all child nodes cannot be recycled because we're in the RCU critical section.
        //  - The index is inside the bound, so the page table entry is valid.
        //  - All page table entries are aligned and accessed with atomic operations only.
        let cur_pte = unsafe { load_pte(cur_pt_ptr.add(start_idx), Ordering::Acquire) };

        if cur_pte.is_present() {
            if cur_pte.is_last(cur_level) {
                break;
            }
            cur_pt_addr = cur_pte.paddr();
            cur_node_guard = None;
            proof {
                let ghost next_idx = pte_index::<C>(va.start, (cur_level - 1) as PagingLevel);
                proof_decl! {
                    let tracked mut new_guard: PageTableGuard<'rcu, C>;
                }
                let tracked mut cont = cursor_own.continuations.tracked_remove(
                    cursor_own.level - 1,
                );
                let tracked child_cont = cont.tracked_make_cont(next_idx, new_guard);
                cursor_own.continuations.tracked_insert(cursor_own.level - 1, cont);
                cursor_own.continuations.tracked_insert(cursor_own.level - 2, child_cont);
                cursor_own.level = (cursor_own.level - 1) as PagingLevel;
            }
            continue;
        }
        // In case the child is absent, we should lock and allocate a new page table node.

        let mut pt_guard = if let Some(pt_guard) = cur_node_guard.take() {
            pt_guard
        } else {
            // SAFETY: The node must be alive for at least `'rcu` since the
            // address is read from the page table node.
            let tracked slot_perm = regions.tracked_borrow_slot(cur_pt_addr);
            let node_ref = unsafe {
                #[verus_spec(with Tracked(slot_perm), Tracked(None))]
                PageTableNodeRef::<'rcu, C>::borrow_paddr(cur_pt_addr)
            };
            node_ref.lock(guard)
        };

        let tracked mut cont = cursor_own.continuations.tracked_remove(cursor_own.level - 1);
        let tracked node_owner = cont.entry_own.tracked_borrow_node();
        #[verus_spec(with
            Tracked(regions.tracked_borrow_slot_owner(cur_pt_addr).metadata_perm.tracked_borrow()),
            Ghost(node_owner.meta_value().stray.id())
        )]
        let stray = pt_guard.stray_mut();
        let is_stray = *(stray.borrow(
            Tracked(
                &cursor_own.cells.tracked_borrow(
                    cont.entry_own.node().slot_vaddr(),
                ).tracked_borrow_value().meta.stray,
            ),
        ));

        proof {
            cursor_own.continuations.tracked_insert(cursor_own.level - 1, cont);
        }

        if is_stray {
            return None;
        }
        let mut cur_entry = pt_guard.entry(start_idx);
        if cur_entry.is_none() {
            let allocated_guard = cur_entry.alloc_if_none(guard).unwrap();
            cur_pt_addr = allocated_guard.start_paddr();
            cur_node_guard = Some(allocated_guard);
            proof {
                let ghost next_idx = pte_index::<C>(va.start, (cur_level - 1) as PagingLevel);
                proof_decl! {
                    let tracked mut new_guard: PageTableGuard<'rcu, C>;
                }
                let tracked mut cont = cursor_own.continuations.tracked_remove(
                    cursor_own.level - 1,
                );
                let tracked child_cont = cont.tracked_make_cont(next_idx, new_guard);
                cursor_own.continuations.tracked_insert(cursor_own.level - 1, cont);
                cursor_own.continuations.tracked_insert(cursor_own.level - 2, child_cont);
                cursor_own.level = (cursor_own.level - 1) as PagingLevel;
            }
        } else if cur_entry.is_node() {
            let ChildRef::PageTable(pt) = cur_entry.to_ref() else {
                unreachable!();
            };

            cur_pt_addr = pt.start_paddr();
            cur_node_guard = None;
            proof {
                let ghost next_idx = pte_index::<C>(va.start, (cur_level - 1) as PagingLevel);
                proof_decl! {
                    let tracked mut new_guard: PageTableGuard<'rcu, C>;
                }
                let tracked mut cont = cursor_own.continuations.tracked_remove(
                    cursor_own.level - 1,
                );
                let tracked child_cont = cont.tracked_make_cont(next_idx, new_guard);
                cursor_own.continuations.tracked_insert(cursor_own.level - 1, cont);
                cursor_own.continuations.tracked_insert(cursor_own.level - 2, child_cont);
                cursor_own.level = (cursor_own.level - 1) as PagingLevel;
            }
        } else {
            break;
        }
    }

    let mut pt_guard = if let Some(pt_guard) = cur_node_guard {
        pt_guard
    } else {
        // SAFETY: The node must be alive for at least `'rcu` since the
        // address is read from the page table node.
        let tracked slot_perm = regions.tracked_borrow_slot(cur_pt_addr);
        let node_ref = unsafe {
            #[verus_spec(with Tracked(slot_perm), Tracked(None))]
            PageTableNodeRef::<'rcu, C>::borrow_paddr(cur_pt_addr)
        };
        node_ref.lock(guard)
    };

    let tracked mut cont = cursor_own.continuations.tracked_remove(cursor_own.level - 1);
    let tracked node_owner = cont.entry_own.tracked_borrow_node();
    #[verus_spec(with
        Tracked(regions.tracked_borrow_slot_owner(cur_pt_addr).metadata_perm.tracked_borrow()),
        Ghost(node_owner.meta_value().stray.id())
    )]
    let stray = pt_guard.stray_mut();
    let is_stray = *(stray.borrow(
        Tracked(
            &cursor_own.cells.tracked_borrow(
                cont.entry_own.node().slot_vaddr(),
            ).tracked_borrow_value().meta.stray,
        ),
    ));

    proof {
        cursor_own.continuations.tracked_insert(cursor_own.level - 1, cont);
    }

    if is_stray {
        return None;
    }
    Some(pt_guard)
}

/// The range conditions under which `dfs_acquire_lock` visits a node at
/// `level` covering `[node_va, node_va + page_size::<C>(level + 1))`.
pub open spec fn dfs_range_ok<C: PageTableConfig>(
    level: PagingLevel,
    node_va: Vaddr,
    va_range: Range<Vaddr>,
) -> bool {
    &&& 1 <= level <= C::NR_LEVELS
    &&& node_va <= va_range.start
    &&& va_range.start < va_range.end
    &&& va_range.end <= node_va + page_size::<C>((level + 1) as PagingLevel)
    &&& node_va % page_size::<C>((level + 1) as PagingLevel)
        == 0
    // The node's children can be addressed without overflow: `va_range.end` may
    // be the end of the address space, but no child starts at or after it.
    &&& va_range.end + page_size::<C>(level) <= usize::MAX + 1
}

/// The node's lock cell is in `cells`, agrees with the node
/// ([`NodeOwner::holds`]), and counts the node's children
/// ([`NodeOwner::count_consistent`]): whoever holds `cells` has locked the
/// node, and can unlock it.
pub open spec fn node_cell_ok<C: PageTableConfig>(
    node: NodeOwner<C>,
    cells: Map<usize, PtLockCell>,
) -> bool {
    &&& cells.contains_key(node.slot_vaddr())
    &&& node.holds(cells[node.slot_vaddr()])
    &&& node.count_consistent(cells[node.slot_vaddr()])
    // The two clauses `holds` cannot carry. A cell taken from its lock has
    // them (`inv_bundle`), and a holder mid-rewiring is not in `cells`.
    &&& crate::specs::mm::page_table::arena_tree::tickets_match(cells[node.slot_vaddr()])
    &&& crate::specs::mm::page_table::arena_tree::tickets_complete(cells[node.slot_vaddr()])
}

/// `cells1` keeps every cell of `cells0`.
pub open spec fn cells_extend(
    cells0: Map<usize, PtLockCell>,
    cells1: Map<usize, PtLockCell>,
) -> bool {
    forall|a: usize| #[trigger]
        cells0.contains_key(a) ==> cells1.contains_key(a) && cells1[a] == cells0[a]
}

/// The page-table node whose metadata slot is at `a` is at or below `prefix`
/// in the page table: every path its slot records extends `prefix`. A node's
/// slot records exactly the node's own path (`metaregion_sound`), so nodes in
/// disjoint subtrees have different addresses.
pub open spec fn addr_under<C: PageTableConfig>(
    regions: MetaRegionOwners,
    a: usize,
    prefix: TreePath<NR_ENTRIES>,
) -> bool {
    forall|p: TreePath<NR_ENTRIES>| #[trigger]
        regions.slot_owners[frame_to_index(meta_to_frame(a))].paths_in_pt.contains(p)
            ==> PageTableOwner::<C>::is_prefix_of(prefix, p)
}

/// A path that does not extend `prefix`, and is at least as long, has no
/// descendant that does.
proof fn lemma_not_prefix_push_tail<C: PageTableConfig>(
    prefix: TreePath<NR_ENTRIES>,
    path: TreePath<NR_ENTRIES>,
    i: int,
)
    requires
        path.inv(),
        0 <= i < NR_ENTRIES,
        prefix.len() <= path.len(),
        !PageTableOwner::<C>::is_prefix_of(prefix, path),
    ensures
        prefix.len() <= path.push_tail(i).len(),
        !PageTableOwner::<C>::is_prefix_of(prefix, path.push_tail(i)),
{
    path.lemma_push_tail_len(i);
    if PageTableOwner::<C>::is_prefix_of(prefix, path.push_tail(i)) {
        assert forall|k: int| 0 <= k < prefix.len() implies prefix[k] == path[k] by {
            path.lemma_push_tail_index(i);
            assert(prefix[k] == path.push_tail(i)[k]);
        }
    }
}

/// In a sound, path-correct subtree at `path`, a node held in `g1` but not in
/// `g0` would be below `prefix`; if no position in the subtree is, its nodes
/// stay unguarded.
proof fn lemma_unguarded_after<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    path: TreePath<NR_ENTRIES>,
    g0: Guards,
    g1: Guards,
    regions: MetaRegionOwners,
    prefix: TreePath<NR_ENTRIES>,
)
    requires
        t.inv(),
        path.inv(),
        path.len() == t.level(),
        t.subtree_satisfies(path, node_unguarded::<C>(g0)),
        t.subtree_satisfies(path, PageTableOwner::<C>::metaregion_sound_pred(regions)),
        t.subtree_satisfies(path, PageTableOwner::<C>::path_correct_pred()),
        g1.guards == g0.guards,
        forall|a: usize| #[trigger]
            g1.held.contains_key(a) ==> g0.held.contains_key(a) || addr_under::<C>(
                regions,
                a,
                prefix,
            ),
        prefix.len() <= path.len(),
        !PageTableOwner::<C>::is_prefix_of(prefix, path),
    ensures
        t.subtree_satisfies(path, node_unguarded::<C>(g1)),
    decreases INC_LEVELS - t.level(),
{
    let f_sound = PageTableOwner::<C>::metaregion_sound_pred(regions);
    let f_path = PageTableOwner::<C>::path_correct_pred();
    let e = t.value();
    assert(f_sound(e, path));
    assert(f_path(e, path));
    if e.is_node() && g1.held.contains_key(e.node().slot_vaddr()) {
        let idx = frame_to_index(e.meta_slot_paddr()->0);
        assert(e.metaregion_sound(regions));
        assert(regions.slot_owners[idx].paths_in_pt.contains(e.path));
    }
    if t.level() < INC_LEVELS - 1 {
        assert forall|i: int|
            0 <= i < t.children().len() && (
            #[trigger] t.children()[i]) is Some implies t.children()[i].unwrap().subtree_satisfies(
            path.push_tail(i),
            node_unguarded::<C>(g1),
        ) by {
            t.lemma_subtree_satisfies_unroll_once(path, node_unguarded::<C>(g0), i);
            t.lemma_subtree_satisfies_unroll_once(path, f_sound, i);
            t.lemma_subtree_satisfies_unroll_once(path, f_path, i);
            lemma_not_prefix_push_tail::<C>(prefix, path, i);
            path.lemma_push_tail_preserves_inv(i);
            lemma_unguarded_after(t.child(i), path.push_tail(i), g0, g1, regions, prefix);
        };
    }
}

/// A node is not at or below `prefix` (as its metadata slot records).
pub open spec fn not_under_pred<C: PageTableConfig>(
    regions: MetaRegionOwners,
    prefix: TreePath<NR_ENTRIES>,
) -> spec_fn(EntryOwner<C>, TreePath<NR_ENTRIES>) -> bool {
    |e: EntryOwner<C>, p: TreePath<NR_ENTRIES>|
        e.is_node() ==> !addr_under::<C>(regions, e.node().slot_vaddr(), prefix)
}

/// In a sound subtree at `path`, which leaves `prefix` at position `k`, no
/// node is at or below `prefix`.
proof fn lemma_subtree_not_under<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    path: TreePath<NR_ENTRIES>,
    regions: MetaRegionOwners,
    prefix: TreePath<NR_ENTRIES>,
    k: int,
)
    requires
        PageTableOwner(t).pt_inv(),
        t.value().path == path,
        path.inv(),
        t.subtree_satisfies(path, PageTableOwner::<C>::metaregion_sound_pred(regions)),
        0 <= k < path.len(),
        k < prefix.len(),
        path[k] != prefix[k],
    ensures
        t.subtree_satisfies(path, not_under_pred::<C>(regions, prefix)),
    decreases INC_LEVELS - t.level(),
{
    let f_sound = PageTableOwner::<C>::metaregion_sound_pred(regions);
    let e = t.value();
    assert(f_sound(e, path));
    if e.is_node() {
        let idx = frame_to_index(e.meta_slot_paddr()->0);
        assert(e.metaregion_sound(regions));
        assert(regions.slot_owners[idx].paths_in_pt.contains(e.path));
    }
    if t.level() < INC_LEVELS - 1 {
        assert forall|i: int|
            0 <= i < t.children().len() && (
            #[trigger] t.children()[i]) is Some implies t.children()[i].unwrap().subtree_satisfies(
            path.push_tail(i),
            not_under_pred::<C>(regions, prefix),
        ) by {
            if e.is_node() {
                PageTableOwner(t).pt_inv_unroll_present(i);
                t.lemma_subtree_satisfies_unroll_once(path, f_sound, i);
                path.lemma_push_tail_preserves_inv(i);
                path.lemma_push_tail_len(i);
                path.lemma_push_tail_index(i);
                lemma_subtree_not_under(t.child(i), path.push_tail(i), regions, prefix, k);
            } else {
                PageTableOwner(t).pt_inv_non_node(i);
            }
        };
    }
}

/// The path of the entry the cursor points to extends the path of every
/// continuation, through that continuation's index.
proof fn lemma_cont_path_prefix<'rcu, C: PageTableConfig>(owner: CursorOwner<'rcu, C>, i: int)
    requires
        owner.inv(),
        owner.level - 1 <= i < owner.guard_level,
    ensures
        PageTableOwner::<C>::is_prefix_of(
            owner.continuations[i].path().push_tail(owner.continuations[i].idx as int),
            owner.continuations[owner.level - 1].path().push_tail(owner.index() as int),
        ),
        owner.continuations[i].path().len() + 1 <= owner.continuations[owner.level
            - 1].path().push_tail(owner.index() as int).len(),
    decreases i - (owner.level - 1),
{
    C::lemma_paging_consts_properties();
    let prefix = owner.continuations[owner.level - 1].path().push_tail(owner.index() as int);
    owner.lemma_inv_continuation(i);
    owner.continuations[i].path().lemma_push_tail_len(owner.continuations[i].idx as int);
    if i > owner.level - 1 {
        lemma_cont_path_prefix(owner, i - 1);
        owner.lemma_inv_continuation(i - 1);
        let ci = owner.continuations[i];
        let cl = owner.continuations[i - 1];
        // The continuation below is the child at this one's index.
        assert(cl.path() == ci.path().push_tail(ci.idx as int)) by {
            if i == 3 {
            } else if i == 2 {
            } else {
                assert(i == 1);
            }
        }
        let a = ci.path().push_tail(ci.idx as int);
        let b = cl.path().push_tail(cl.idx as int);
        cl.path().lemma_push_tail_len(cl.idx as int);
        assert forall|m: int| 0 <= m < a.len() implies a[m] == prefix[m] by {
            cl.path().lemma_push_tail_index(cl.idx as int);
            assert(a[m] == b[m]);
        }
    }
}

/// Once the cursor's current entry is replaced by a non-node, no node left in
/// the cursor's tree is at or below the current entry's path.
pub proof fn lemma_cursor_nodes_not_under<'rcu, C: PageTableConfig>(
    owner: CursorOwner<'rcu, C>,
    regions: MetaRegionOwners,
)
    requires
        owner.inv(),
        owner.metaregion_sound(regions),
        !owner.cur_entry_owner().is_node(),
    ensures
        forall|i: int|
            #![trigger owner.continuations[i]]
            owner.level - 1 <= i < owner.guard_level ==> owner.continuations[i].map_children(
                not_under_pred::<C>(
                    regions,
                    owner.continuations[owner.level - 1].path().push_tail(owner.index() as int),
                ),
            ),
        forall|i: int|
            #![trigger owner.continuations[i]]
            owner.level - 1 <= i < owner.guard_level ==> !addr_under::<C>(
                regions,
                owner.continuations[i].entry_own.node().slot_vaddr(),
                owner.continuations[owner.level - 1].path().push_tail(owner.index() as int),
            ),
{
    let prefix = owner.continuations[owner.level - 1].path().push_tail(owner.index() as int);
    let f_sound = PageTableOwner::<C>::metaregion_sound_pred(regions);
    let h = not_under_pred::<C>(regions, prefix);
    assert forall|i: int|
        #![trigger owner.continuations[i]]
        owner.level - 1 <= i < owner.guard_level implies owner.continuations[i].map_children(h) by {
        owner.lemma_inv_continuation(i);
        lemma_cont_path_prefix(owner, i);
        let cont = owner.continuations[i];
        let k = cont.path().len() as int;
        cont.path().lemma_push_tail_len(cont.idx as int);
        cont.path().lemma_push_tail_index(cont.idx as int);
        assert(prefix[k] == cont.idx);
        assert(cont.map_children(f_sound));
        reveal(CursorContinuation::map_children);
        assert forall|j: int|
            #![trigger cont.children[j]]
            0 <= j < cont.children.len()
                && cont.children[j] is Some implies cont.children[j]->0.subtree_satisfies(
            cont.path().push_tail(j),
            h,
        ) by {
            cont.lemma_pt_inv_children_unroll(j);
            cont.lemma_inv_children_rel_unroll(j);
            let child = cont.children[j]->0;
            let pj = cont.path().push_tail(j);
            cont.path().lemma_push_tail_len(j);
            cont.path().lemma_push_tail_index(j);
            assert(cont.entry_own.path.inv());
            cont.path().lemma_push_tail_preserves_inv(j);
            if j == cont.idx {
                // Only the current continuation has a child at its index: the
                // entry the cursor points to, which is not a node.
                assert(i == owner.level - 1);
                assert(!child.value().is_node());
                assert forall|m: int| 0 <= m < NR_ENTRIES implies !child.has_child(m) by {
                    PageTableOwner(child).pt_inv_non_node(m);
                }
            } else {
                lemma_subtree_not_under(child, pj, regions, prefix, k);
            }
        }
    }
    reveal(CursorOwner::path_metaregion_sound);
    assert forall|i: int|
        #![trigger owner.continuations[i]]
        owner.level - 1 <= i < owner.guard_level implies !addr_under::<C>(
        regions,
        owner.continuations[i].entry_own.node().slot_vaddr(),
        prefix,
    ) by {
        owner.lemma_inv_continuation(i);
        lemma_cont_path_prefix(owner, i);
        let e = owner.continuations[i].entry_own;
        assert(e.metaregion_sound(regions));
        let idx = frame_to_index(e.meta_slot_paddr()->0);
        assert(regions.slot_owners[idx].paths_in_pt.contains(e.path));
    }
}

/// Every page-table node below `t` whose range overlaps `[va_start, va_end)`
/// has its lock cell in `cells` ([`node_cell_ok`]): exactly the nodes
/// `dfs_acquire_lock` locks.
pub open spec fn dfs_locked_below<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells: Map<usize, PtLockCell>,
    node_va: int,
    va_start: int,
    va_end: int,
    depth: nat,
) -> bool
    decreases depth,
{
    depth > 0 && t.value().is_node() && t.value().node().level() > 1 ==> {
        let ps = page_size::<C>(t.value().node().level()) as int;
        forall|i: int|
            #![trigger t.child(i)]
            0 <= i < NR_ENTRIES && (va_start - node_va) / ps <= i < ceil_div(va_end - node_va, ps)
                && t.child(i).value().is_node() ==> {
                let cva = node_va + i * ps;
                &&& node_cell_ok(t.child(i).value().node(), cells)
                &&& dfs_locked_below(
                    t.child(i),
                    cells,
                    cva,
                    if va_start < cva {
                        cva
                    } else {
                        va_start
                    },
                    if va_end < cva + ps {
                        va_end
                    } else {
                        cva + ps
                    },
                    (depth - 1) as nat,
                )
            }
    }
}

/// [`dfs_locked_below`] survives adding cells.
proof fn lemma_dfs_locked_below_extend<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    c0: Map<usize, PtLockCell>,
    c1: Map<usize, PtLockCell>,
    node_va: int,
    va_start: int,
    va_end: int,
    depth: nat,
)
    requires
        dfs_locked_below(t, c0, node_va, va_start, va_end, depth),
        cells_extend(c0, c1),
    ensures
        dfs_locked_below(t, c1, node_va, va_start, va_end, depth),
    decreases depth,
{
    if depth > 0 && t.value().is_node() && t.value().node().level() > 1 {
        let ps = page_size::<C>(t.value().node().level()) as int;
        assert forall|i: int|
            #![trigger t.child(i)]
            0 <= i < NR_ENTRIES && (va_start - node_va) / ps <= i < ceil_div(va_end - node_va, ps)
                && t.child(i).value().is_node() implies {
            let cva = node_va + i * ps;
            &&& node_cell_ok(t.child(i).value().node(), c1)
            &&& dfs_locked_below(
                t.child(i),
                c1,
                cva,
                if va_start < cva {
                    cva
                } else {
                    va_start
                },
                if va_end < cva + ps {
                    va_end
                } else {
                    cva + ps
                },
                (depth - 1) as nat,
            )
        } by {
            let cva = node_va + i * ps;
            assert(c0.contains_key(t.child(i).value().node().slot_vaddr()));
            lemma_dfs_locked_below_extend(
                t.child(i),
                c0,
                c1,
                cva,
                if va_start < cva {
                    cva
                } else {
                    va_start
                },
                if va_end < cva + ps {
                    va_end
                } else {
                    cva + ps
                },
                (depth - 1) as nat,
            );
        }
    }
}

/// The node's lock cell is in `cells`, belongs to the node's lock, and is
/// ready to be unlocked. Unlike [`node_cell_ok`], this does not say the cell's
/// PTE model agrees with the node's; whoever holds both can recover that
/// ([`NodeOwner::tracked_lemma_holds`]).
pub open spec fn node_cell_held<C: PageTableConfig>(
    node: NodeOwner<C>,
    cells: Map<usize, PtLockCell>,
) -> bool {
    &&& cells.contains_key(node.slot_vaddr())
    &&& cells[node.slot_vaddr()].lock_const() == node.meta_value().lock.constant()
    &&& cells[node.slot_vaddr()].inv_bundle()
}

/// Like [`dfs_locked_below`], with the weaker [`node_cell_held`]: what the
/// cursor's lock invariant gives, and what `dfs_release_lock` needs.
pub open spec fn dfs_held_below<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells: Map<usize, PtLockCell>,
    node_va: int,
    va_start: int,
    va_end: int,
    depth: nat,
) -> bool
    decreases depth,
{
    depth > 0 && t.value().is_node() && t.value().node().level() > 1 ==> {
        let ps = page_size::<C>(t.value().node().level()) as int;
        forall|i: int|
            #![trigger t.child(i)]
            0 <= i < NR_ENTRIES && (va_start - node_va) / ps <= i < ceil_div(va_end - node_va, ps)
                && t.child(i).value().is_node() ==> {
                let cva = node_va + i * ps;
                &&& node_cell_held(t.child(i).value().node(), cells)
                &&& dfs_held_below(
                    t.child(i),
                    cells,
                    cva,
                    if va_start < cva {
                        cva
                    } else {
                        va_start
                    },
                    if va_end < cva + ps {
                        va_end
                    } else {
                        cva + ps
                    },
                    (depth - 1) as nat,
                )
            }
    }
}

/// Every slot that the DFS over `[va_start, va_end)` visits is present: the
/// completeness `dfs_acquire_lock` and `dfs_release_lock` need, shaped like
/// [`dfs_held_below`], and what the cursor keeps over its range. Slots outside
/// the range may have been lent out. Unlike the DFS, it also covers the frame
/// slots of level-1 nodes.
pub open spec fn pt_complete_in_range<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    node_va: int,
    va_start: int,
    va_end: int,
    depth: nat,
) -> bool
    decreases depth,
{
    depth > 0 && t.value().is_node() ==> {
        let ps = page_size::<C>(t.value().node().level()) as int;
        forall|i: int|
            #![trigger t.has_child(i)]
            0 <= i < NR_ENTRIES && (va_start - node_va) / ps <= i < ceil_div(va_end - node_va, ps)
                ==> {
                let cva = node_va + i * ps;
                &&& t.has_child(i)
                &&& pt_complete_in_range(
                    t.child(i),
                    cva,
                    if va_start < cva {
                        cva
                    } else {
                        va_start
                    },
                    if va_end < cva + ps {
                        va_end
                    } else {
                        cva + ps
                    },
                    (depth - 1) as nat,
                )
            }
    }
}

/// Below `t`, only the slots that cover part of `[va_start, va_end)` hold
/// page-table nodes: a slot outside the range holds at most a non-node entry.
///
/// This is what a cursor owns below its guard node. Another cursor may lock
/// the nodes outside its range, so it holds none of them. It does hold the
/// entries of the nodes it has locked, so non-node entries outside the range
/// (e.g. frames from splitting a huge page) are its own.
pub open spec fn pt_nodes_in_range<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    node_va: int,
    va_start: int,
    va_end: int,
    depth: nat,
) -> bool
    decreases depth,
{
    depth > 0 && t.value().is_node() ==> {
        let ps = page_size::<C>(t.value().node().level()) as int;
        forall|i: int|
            #![trigger t.has_child(i)]
            0 <= i < NR_ENTRIES && t.has_child(i) ==> if (va_start - node_va) / ps <= i < ceil_div(
                va_end - node_va,
                ps,
            ) {
                let cva = node_va + i * ps;
                pt_nodes_in_range(
                    t.child(i),
                    cva,
                    if va_start < cva {
                        cva
                    } else {
                        va_start
                    },
                    if va_end < cva + ps {
                        va_end
                    } else {
                        cva + ps
                    },
                    (depth - 1) as nat,
                )
            } else {
                !t.child(i).value().is_node()
            }
    }
}

/// `t` is not a node, or a node none of whose children is a node: e.g. a
/// frame, or a freshly allocated or split node.
pub open spec fn pt_flat<C: PageTableConfig>(t: OwnerSubtree<C>) -> bool {
    t.value().is_node() ==> forall|i: int|
        0 <= i < NR_ENTRIES && #[trigger] t.has_child(i) ==> !t.child(i).value().is_node()
}

/// A flat subtree ([`pt_flat`]) has nodes only in any range.
pub proof fn lemma_pt_nodes_in_range_flat<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    node_va: int,
    va_start: int,
    va_end: int,
    depth: nat,
)
    requires
        pt_flat(t),
    ensures
        pt_nodes_in_range(t, node_va, va_start, va_end, depth),
{
    reveal_with_fuel(pt_nodes_in_range, 2);
}

/// `new` maps what `old` maps in `[va_start, va_end)`: its mappings are
/// some of `old`'s, including every one that overlaps the range. (It may
/// also keep some outside the range, e.g. the frames of a locked node.)
///
/// This holds for a well-formed `old` at its own path, whose VA is `node_va`.
pub open spec fn pt_view_pruned<C: PageTableConfig>(
    old: OwnerSubtree<C>,
    new: OwnerSubtree<C>,
    node_va: int,
    va_start: int,
    va_end: int,
) -> bool {
    let path = old.value().path;
    PageTableOwner(old).pt_inv() && path.inv() && path.len() == old.level()
        && old.value().parent_level + old.level() == C::NR_LEVELS + 1 && node_va == vaddr_of::<C>(
        path,
    ) ==> {
        &&& PageTableOwner(new).view_rec(path).subset_of(PageTableOwner(old).view_rec(path))
        &&& forall|m: crate::specs::mm::page_table::Mapping|
            #[trigger] PageTableOwner(old).view_rec(path).contains(m) && va_start < m.va_range.end
                && m.va_range.start < va_end ==> PageTableOwner(new).view_rec(path).contains(m)
    }
}

/// A slot of a node at `node_va` whose index is outside the range that
/// [`pt_nodes_in_range`] and [`pt_complete_in_range`] check lies entirely
/// outside `[va_start, va_end)`.
proof fn lemma_slot_outside_range(node_va: int, va_start: int, va_end: int, ps: int, i: int)
    requires
        ps > 0,
        0 <= i,
        !((va_start - node_va) / ps <= i < ceil_div(va_end - node_va, ps)),
    ensures
        node_va + (i + 1) * ps <= va_start || va_end <= node_va + i * ps,
{
    use vstd::arithmetic::div_mod::*;
    use vstd::arithmetic::mul::*;

    let x = va_start - node_va;
    let z = va_end - node_va + ps - 1;
    lemma_fundamental_div_mod(x, ps);
    lemma_mod_bound(x, ps);
    lemma_fundamental_div_mod(z, ps);
    lemma_mod_bound(z, ps);
    lemma_mul_is_commutative(ps, x / ps);
    lemma_mul_is_commutative(ps, z / ps);
    lemma_mul_is_distributive_add_other_way(ps, i, 1);
    if i < x / ps {
        lemma_mul_inequality(i + 1, x / ps, ps);
    } else {
        lemma_mul_inequality(z / ps, i, ps);
    }
}

/// `new` is `old` pruned to `[va_start, va_end)`: the same root, with only
/// the nodes in the range ([`pt_nodes_in_range`]), everything of the range
/// that `old` has, and the same mappings in the range ([`pt_view_pruned`]).
pub open spec fn pt_pruned<C: PageTableConfig>(
    old: OwnerSubtree<C>,
    new: OwnerSubtree<C>,
    node_va: int,
    va_start: int,
    va_end: int,
    depth: nat,
) -> bool {
    &&& new.value() == old.value()
    &&& new.level() == old.level()
    &&& new.inv()
    &&& pt_nodes_in_range(new, node_va, va_start, va_end, depth)
    &&& pt_complete_in_range(old, node_va, va_start, va_end, depth) ==> pt_complete_in_range(
        new,
        node_va,
        va_start,
        va_end,
        depth,
    )
    &&& pt_view_pruned(old, new, node_va, va_start, va_end)
}

/// Prunes `t` to what a cursor over `[va_start, va_end)` owns: drops every
/// node outside the range, recursively below the slots in the range.
pub proof fn tracked_prune_to_range<C: PageTableConfig>(
    tracked t: OwnerSubtree<C>,
    node_va: int,
    va_start: int,
    va_end: int,
    depth: nat,
) -> (tracked r: OwnerSubtree<C>)
    requires
        t.inv(),
    ensures
        pt_pruned(t, r, node_va, va_start, va_end, depth),
    decreases depth, NR_ENTRIES + 1,
{
    if depth == 0 || !t.value().is_node() {
        return t;
    }
    let ghost t0 = t;
    let ps = page_size::<C>(t.value().node().level()) as int;
    assert(<EntryOwner<C> as TreeNodeValue<INC_LEVELS>>::la_inv(t.value(), t.level()));
    crate::specs::mm::page_table::cursor::page_size_lemmas::lemma_page_size_ge_base::<C>(
        t.value().node().level(),
    );
    let level = t.level();
    let tracked (value, children) = t.tracked_into_parts();
    let tracked mut children = children;
    assert forall|j: int| 0 <= j < NR_ENTRIES && #[trigger] children[j] is Some implies children[j]->0.inv()
        && children[j]->0.level() == level + 1 by {
        assert(t0.has_child(j));
    }
    tracked_prune_children(&mut children, 0, node_va, va_start, va_end, ps, depth, level);
    let tracked r = OwnerSubtree::tracked_new(value, level, children);
    OwnerSubtree::<C>::lemma_new_properties(value, level, children);
    assert(r.children() == children);
    assert(r.inv()) by {
        assert(t0.inv_node());
        assert(r.inv_children());
        assert forall|j: int| 0 <= j < NR_ENTRIES implies match #[trigger] r.children()[j] {
            Some(child) => child.inv(),
            None => true,
        } by {}
    }
    assert(pt_nodes_in_range(r, node_va, va_start, va_end, depth)) by {
        assert forall|i: int|
            #![trigger r.has_child(i)]
            0 <= i < NR_ENTRIES && r.has_child(i) implies if (va_start - node_va) / ps <= i
                < ceil_div(va_end - node_va, ps) {
                let cva = node_va + i * ps;
                pt_nodes_in_range(
                    r.child(i),
                    cva,
                    if va_start < cva {
                        cva
                    } else {
                        va_start
                    },
                    if va_end < cva + ps {
                        va_end
                    } else {
                        cva + ps
                    },
                    (depth - 1) as nat,
                )
            } else {
                !r.child(i).value().is_node()
            } by {}
    }
    assert(pt_complete_in_range(t0, node_va, va_start, va_end, depth) ==> pt_complete_in_range(
        r,
        node_va,
        va_start,
        va_end,
        depth,
    )) by {
        if pt_complete_in_range(t0, node_va, va_start, va_end, depth) {
            assert forall|i: int|
                #![trigger r.children()[i]]
                0 <= i < NR_ENTRIES && (va_start - node_va) / ps <= i < ceil_div(
                    va_end - node_va,
                    ps,
                ) implies {
                let cva = node_va + i * ps;
                &&& r.has_child(i)
                &&& pt_complete_in_range(
                    r.child(i),
                    cva,
                    if va_start < cva {
                        cva
                    } else {
                        va_start
                    },
                    if va_end < cva + ps {
                        va_end
                    } else {
                        cva + ps
                    },
                    (depth - 1) as nat,
                )
            } by {
                assert(t0.has_child(i));
            }
            assert(r.value() == t0.value());
        }
    }
    assert(pt_view_pruned(t0, r, node_va, va_start, va_end)) by {
        lemma_prune_view(t0, r, node_va, va_start, va_end, depth);
    }
    assert(r.value() == t0.value() && r.level() == t0.level());
    r
}

/// The step of [`pt_view_pruned`] for [`tracked_prune_to_range`]: the
/// children that the pruning keeps are pruned, and those it drops are
/// nodes outside the range.
#[verifier::spinoff_prover]
proof fn lemma_prune_view<C: PageTableConfig>(
    t0: OwnerSubtree<C>,
    r: OwnerSubtree<C>,
    node_va: int,
    va_start: int,
    va_end: int,
    depth: nat,
)
    requires
        depth > 0,
        t0.inv(),
        r.inv(),
        t0.value().is_node(),
        r.value() == t0.value(),
        r.level() == t0.level(),
        forall|j: int|
            #![trigger r.children()[j]]
            0 <= j < NR_ENTRIES ==> {
                let ps = page_size::<C>(t0.value().node().level()) as int;
                let cva = node_va + j * ps;
                if (va_start - node_va) / ps <= j < ceil_div(va_end - node_va, ps) {
                    &&& t0.children()[j] is Some <==> r.children()[j] is Some
                    &&& t0.children()[j] is Some ==> pt_pruned(
                        t0.children()[j]->0,
                        r.children()[j]->0,
                        cva,
                        if va_start < cva {
                            cva
                        } else {
                            va_start
                        },
                        if va_end < cva + ps {
                            va_end
                        } else {
                            cva + ps
                        },
                        (depth - 1) as nat,
                    )
                } else if t0.children()[j] is Some && t0.children()[j]->0.value().is_node() {
                    r.children()[j] is None
                } else {
                    r.children()[j] == t0.children()[j]
                }
            },
    ensures
        pt_view_pruned(t0, r, node_va, va_start, va_end),
{
    let path = t0.value().path;
    let o = PageTableOwner(t0);
    let n = PageTableOwner(r);
    if o.pt_inv() && path.inv() && path.len() == t0.level() && t0.value().parent_level + t0.level()
        == C::NR_LEVELS + 1 && node_va == vaddr_of::<C>(path) {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        assert(<EntryOwner<C> as TreeNodeValue<INC_LEVELS>>::la_inv(t0.value(), t0.level()));
        let ps = page_size::<C>(t0.value().node().level()) as int;
        crate::specs::mm::page_table::cursor::page_size_lemmas::lemma_page_size_ge_base::<C>(
            t0.value().node().level(),
        );
        // A node is above the leaf level.
        assert(t0.value().inv());
        assert(t0.value().node().inv());
        assert(path.len() < C::NR_LEVELS);
        {
            // What a child at slot `i` of `t0` needs for `pt_view_pruned` and
            // `lemma_view_rec_vaddr_range`.
            assert forall|i: int|
                #![trigger t0.children()[i]]
                0 <= i < NR_ENTRIES && t0.children()[i] is Some implies {
                    let c = t0.children()[i]->0;
                    let cp = path.push_tail(i);
                    &&& c.value().path == cp
                    &&& PageTableOwner(c).pt_inv()
                    &&& cp.inv()
                    &&& cp.len() == c.level()
                    &&& cp.len() <= C::NR_LEVELS
                    &&& c.value().parent_level + c.level() == C::NR_LEVELS + 1
                    &&& c.value().parent_level == (C::NR_LEVELS + 1 - c.level()) as PagingLevel
                    &&& vaddr_of::<C>(cp) == node_va + i * ps
                } by {
                assert(t0.has_child(i));
                o.pt_inv_unroll_present(i);
                path.lemma_push_tail_preserves_inv(i);
                PageTableOwner::<C>::lemma_vaddr_push_tail_eq(path, i);
                lemma_vaddr_of_eq_int::<C>(path);
                lemma_vaddr_of_eq_int::<C>(path.push_tail(i));
                assert(t0.inv_children());
            }
            assert forall|m: crate::specs::mm::page_table::Mapping|
                #[trigger] n.view_rec(path).contains(m) implies o.view_rec(path).contains(m) by {
                let i = n.view_rec_contains_choose(path, m);
                assert(t0.children()[i] is Some);
                let cp = path.push_tail(i);
                assert(PageTableOwner(t0.children()[i]->0).view_rec(cp).contains(m));
                o.lemma_view_rec_contains_intro(path, m, i);
            }
            assert forall|m: crate::specs::mm::page_table::Mapping|
                #[trigger] o.view_rec(path).contains(m) && va_start < m.va_range.end
                    && m.va_range.start < va_end implies n.view_rec(path).contains(m) by {
                let i = o.view_rec_contains_choose(path, m);
                let c = t0.children()[i]->0;
                let cp = path.push_tail(i);
                let cva = node_va + i * ps;
                PageTableOwner(c).lemma_view_rec_vaddr_range(cp, m);
                assert(cva <= m.va_range.start && m.va_range.end <= cva + ps);
                if !((va_start - node_va) / ps <= i < ceil_div(va_end - node_va, ps)) {
                    lemma_slot_outside_range(node_va, va_start, va_end, ps, i);
                    assert(cva + ps == node_va + (i + 1) * ps) by (nonlinear_arith)
                        requires
                            cva == node_va + i * ps,
                    ;
                }
                assert(r.children()[i] is Some);
                assert(PageTableOwner(r.children()[i]->0).view_rec(cp).contains(m));
                n.lemma_view_rec_contains_intro(path, m, i);
            }
            assert(n.view_rec(path).subset_of(o.view_rec(path)));
        }
    }
}

/// [`tracked_prune_to_range`] on the children of a node, from slot `i` on.
proof fn tracked_prune_children<C: PageTableConfig>(
    tracked children: &mut Seq<Option<OwnerSubtree<C>>>,
    i: int,
    node_va: int,
    va_start: int,
    va_end: int,
    ps: int,
    depth: nat,
    level: nat,
)
    requires
        0 <= i <= NR_ENTRIES,
        old(children).len() == NR_ENTRIES,
        depth > 0,
        forall|j: int|
            0 <= j < NR_ENTRIES && #[trigger] old(children)[j] is Some ==> old(children)[j]->0.inv()
                && old(children)[j]->0.level() == level + 1,
    ensures
        final(children).len() == NR_ENTRIES,
        forall|j: int| 0 <= j < i ==> #[trigger] final(children)[j] == old(children)[j],
        forall|j: int|
            #![trigger final(children)[j]]
            i <= j < NR_ENTRIES ==> {
                let cva = node_va + j * ps;
                if (va_start - node_va) / ps <= j < ceil_div(va_end - node_va, ps) {
                    &&& old(children)[j] is Some <==> final(children)[j] is Some
                    &&& old(children)[j] is Some ==> pt_pruned(
                        old(children)[j]->0,
                        final(children)[j]->0,
                        cva,
                        if va_start < cva {
                            cva
                        } else {
                            va_start
                        },
                        if va_end < cva + ps {
                            va_end
                        } else {
                            cva + ps
                        },
                        (depth - 1) as nat,
                    )
                } else if old(children)[j] is Some && old(children)[j]->0.value().is_node() {
                    final(children)[j] is None
                } else {
                    final(children)[j] == old(children)[j]
                }
            },
    decreases depth, NR_ENTRIES - i,
{
    if i < NR_ENTRIES {
        let ghost c0 = *children;
        let cva = node_va + i * ps;
        let tracked c = children.tracked_remove(i);
        let tracked c2 = match c {
            Some(ch) => {
                if (va_start - node_va) / ps <= i < ceil_div(va_end - node_va, ps) {
                    Some(
                        tracked_prune_to_range(
                            ch,
                            cva,
                            if va_start < cva {
                                cva
                            } else {
                                va_start
                            },
                            if va_end < cva + ps {
                                va_end
                            } else {
                                cva + ps
                            },
                            (depth - 1) as nat,
                        ),
                    )
                } else if ch.value().is_node() {
                    None
                } else {
                    Some(ch)
                }
            },
            None => None,
        };
        children.tracked_insert(i, c2);
        assert(*children == c0.update(i, c2));
        tracked_prune_children(children, i + 1, node_va, va_start, va_end, ps, depth, level);
    }
}

/// A complete subtree is complete on any range.
pub proof fn lemma_pt_complete_in_range_from_complete<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    node_va: int,
    va_start: int,
    va_end: int,
    depth: nat,
)
    requires
        PageTableOwner(t).pt_complete_at(depth),
    ensures
        pt_complete_in_range(t, node_va, va_start, va_end, depth),
    decreases depth,
{
    if depth > 0 && t.value().is_node() {
        let ps = page_size::<C>(t.value().node().level()) as int;
        assert forall|i: int|
            #![trigger t.has_child(i)]
            0 <= i < NR_ENTRIES && (va_start - node_va) / ps <= i < ceil_div(
                va_end - node_va,
                ps,
            ) implies {
            let cva = node_va + i * ps;
            &&& t.has_child(i)
            &&& pt_complete_in_range(
                t.child(i),
                cva,
                if va_start < cva {
                    cva
                } else {
                    va_start
                },
                if va_end < cva + ps {
                    va_end
                } else {
                    cva + ps
                },
                (depth - 1) as nat,
            )
        } by {
            let cva = node_va + i * ps;
            assert(t.has_child(i));
            lemma_pt_complete_in_range_from_complete(
                t.child(i),
                cva,
                if va_start < cva {
                    cva
                } else {
                    va_start
                },
                if va_end < cva + ps {
                    va_end
                } else {
                    cva + ps
                },
                (depth - 1) as nat,
            );
        }
    }
}

/// [`PageTableOwner::pt_inv_unroll`] for a slot the DFS visits, given only
/// [`pt_complete_in_range`].
pub proof fn lemma_pt_complete_in_range_unroll<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    node_va: int,
    va_start: int,
    va_end: int,
    i: int,
)
    requires
        PageTableOwner(t).pt_inv(),
        pt_complete_in_range(t, node_va, va_start, va_end, (INC_LEVELS - t.level()) as nat),
        t.value().is_node(),
        0 <= i < NR_ENTRIES,
        (va_start - node_va) / (page_size::<C>(t.value().node().level()) as int) <= i < ceil_div(
            va_end - node_va,
            page_size::<C>(t.value().node().level()) as int,
        ),
    ensures
        t.has_child(i),
        PageTableOwner::<C>::pt_edge_at(t, i),
        PageTableOwner(t.child(i)).pt_inv(),
        ({
            let ps = page_size::<C>(t.value().node().level()) as int;
            let cva = node_va + i * ps;
            pt_complete_in_range(
                t.child(i),
                cva,
                if va_start < cva {
                    cva
                } else {
                    va_start
                },
                if va_end < cva + ps {
                    va_end
                } else {
                    cva + ps
                },
                (INC_LEVELS - t.child(i).level()) as nat,
            )
        }),
{
    assert(<EntryOwner<C> as TreeNodeValue<INC_LEVELS>>::la_inv(t.value(), t.level()));
    assert(t.level() < INC_LEVELS - 1);
    assert(t.has_child(i));
    PageTableOwner(t).pt_inv_unroll_present(i);
    assert(t.inv_children());
    assert(t.child(i).level() == t.level() + 1);
}

/// A node whose whole span lies in the range is complete: every slot is
/// visited, all the way down.
#[verifier::spinoff_prover]
pub proof fn lemma_pt_complete_in_range_covering<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    node_va: int,
    va_start: int,
    va_end: int,
)
    requires
        PageTableOwner(t).pt_inv(),
        pt_complete_in_range(t, node_va, va_start, va_end, (INC_LEVELS - t.level()) as nat),
        t.value().is_node() ==> {
            &&& va_start <= node_va
            &&& node_va + page_size::<C>((t.value().node().level() + 1) as PagingLevel) <= va_end
        },
    ensures
        PageTableOwner(t).pt_complete(),
    decreases INC_LEVELS - t.level(),
{
    use crate::specs::mm::page_table::cursor::page_size_lemmas::*;
    use vstd::arithmetic::div_mod::*;
    use vstd::arithmetic::mul::*;
    if t.value().is_node() && t.level() < INC_LEVELS {
        assert(<EntryOwner<C> as TreeNodeValue<INC_LEVELS>>::la_inv(t.value(), t.level()));
        let level = t.value().node().level();
        C::lemma_paging_consts_properties();
        lemma_page_size_next::<C>(level);
        crate::arch::mm::lemma_nr_subpage_per_huge_eq_nr_entries();
        let ps = page_size::<C>(level) as int;
        assert(NR_ENTRIES * ps <= va_end - node_va);
        assert((va_start - node_va) / ps <= 0) by {
            lemma_div_is_ordered(va_start - node_va, 0, ps);
        };
        assert(ceil_div(va_end - node_va, ps) >= NR_ENTRIES) by {
            lemma_div_is_ordered(NR_ENTRIES * ps, va_end - node_va + ps - 1, ps);
            lemma_div_multiples_vanish(NR_ENTRIES as int, ps);
        };
        let depth = (INC_LEVELS - t.level()) as nat;
        assert(depth > 0);
        assert forall|i: int|
            #![trigger t.has_child(i)]
            0 <= i < NR_ENTRIES implies t.has_child(i) && PageTableOwner(
                t.child(i),
            ).pt_complete_at((depth - 1) as nat) by {
            lemma_pt_complete_in_range_unroll(t, node_va, va_start, va_end, i);
            let cva = node_va + i * ps;
            assert(va_start <= cva) by {
                lemma_mul_nonnegative(i, ps);
            };
            assert(cva + ps <= va_end) by {
                lemma_mul_inequality(i + 1, NR_ENTRIES as int, ps);
                lemma_mul_is_distributive_add_other_way(ps, i, 1);
            };
            let c = t.child(i);
            if c.value().is_node() {
                assert(<EntryOwner<C> as TreeNodeValue<INC_LEVELS>>::la_inv(c.value(), c.level()));
                assert(c.value().node().level() + 1 == level);
            }
            lemma_pt_complete_in_range_covering(c, cva, cva, cva + ps);
            assert(c.level() == t.level() + 1);
            assert((INC_LEVELS - c.level()) as nat == (depth - 1) as nat);
        }
        // One unfolding of `pt_complete_at` at a positive depth is exactly
        // the fact just proved.
        assert(PageTableOwner(t).pt_complete_at(depth)) by {
            reveal_with_fuel(PageTableOwner::pt_complete_at, 1);
        }
    }
}

/// [`dfs_held_below`] survives changing cells only below `prefix`, in a
/// sound, path-correct subtree that is not below `prefix`.
proof fn lemma_dfs_held_below_agree<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    path: TreePath<NR_ENTRIES>,
    c0: Map<usize, PtLockCell>,
    c1: Map<usize, PtLockCell>,
    regions: MetaRegionOwners,
    prefix: TreePath<NR_ENTRIES>,
    node_va: int,
    va_start: int,
    va_end: int,
    depth: nat,
)
    requires
        PageTableOwner(t).pt_inv(),
        pt_complete_in_range(t, node_va, va_start, va_end, depth),
        path.inv(),
        path.len() == t.level(),
        dfs_held_below(t, c0, node_va, va_start, va_end, depth),
        t.subtree_satisfies(path, PageTableOwner::<C>::metaregion_sound_pred(regions)),
        t.subtree_satisfies(path, PageTableOwner::<C>::path_correct_pred()),
        forall|a: usize| #[trigger]
            c0.contains_key(a) && !addr_under::<C>(regions, a, prefix) ==> c1.contains_key(a)
                && c1[a] == c0[a],
        prefix.len() <= path.len(),
        !PageTableOwner::<C>::is_prefix_of(prefix, path),
    ensures
        dfs_held_below(t, c1, node_va, va_start, va_end, depth),
    decreases depth,
{
    let f_sound = PageTableOwner::<C>::metaregion_sound_pred(regions);
    let f_path = PageTableOwner::<C>::path_correct_pred();
    if depth > 0 && t.value().is_node() && t.value().node().level() > 1 {
        let ps = page_size::<C>(t.value().node().level()) as int;
        assert forall|i: int|
            #![trigger t.child(i)]
            0 <= i < NR_ENTRIES && (va_start - node_va) / ps <= i < ceil_div(va_end - node_va, ps)
                && t.child(i).value().is_node() implies {
            let cva = node_va + i * ps;
            &&& node_cell_held(t.child(i).value().node(), c1)
            &&& dfs_held_below(
                t.child(i),
                c1,
                cva,
                if va_start < cva {
                    cva
                } else {
                    va_start
                },
                if va_end < cva + ps {
                    va_end
                } else {
                    cva + ps
                },
                (depth - 1) as nat,
            )
        } by {
            let cva = node_va + i * ps;
            assert(t.has_child(i));
            PageTableOwner(t).pt_inv_unroll_present(i);
            t.lemma_subtree_satisfies_unroll_once(path, f_sound, i);
            t.lemma_subtree_satisfies_unroll_once(path, f_path, i);
            lemma_not_prefix_push_tail::<C>(prefix, path, i);
            path.lemma_push_tail_preserves_inv(i);
            let c = t.child(i);
            assert(f_sound(c.value(), path.push_tail(i)));
            assert(f_path(c.value(), path.push_tail(i)));
            let a = c.value().node().slot_vaddr();
            let idx = frame_to_index(c.value().meta_slot_paddr()->0);
            assert(c.value().metaregion_sound(regions));
            assert(regions.slot_owners[idx].paths_in_pt.contains(c.value().path));
            assert(!addr_under::<C>(regions, a, prefix));
            assert(c0.contains_key(a));
            lemma_dfs_held_below_agree(
                c,
                path.push_tail(i),
                c0,
                c1,
                regions,
                prefix,
                cva,
                if va_start < cva {
                    cva
                } else {
                    va_start
                },
                if va_end < cva + ps {
                    va_end
                } else {
                    cva + ps
                },
                (depth - 1) as nat,
            );
        }
    }
}

/// [`idx_range_spec`]'s casts are exact.
proof fn lemma_idx_range_spec_exact<C: PageTableConfig>(
    level: PagingLevel,
    node_va: Vaddr,
    va_range: Range<Vaddr>,
)
    requires
        dfs_range_ok::<C>(level, node_va, va_range),
    ensures
        idx_range_spec::<C>(level, node_va, va_range.start, va_range.end).0 as int == (
        va_range.start - node_va) / (page_size::<C>(level) as int),
        idx_range_spec::<C>(level, node_va, va_range.start, va_range.end).1 as int == ceil_div(
            va_range.end - node_va,
            page_size::<C>(level) as int,
        ),
{
    use crate::specs::mm::page_table::cursor::page_size_lemmas::*;
    use vstd::arithmetic::div_mod::*;
    C::lemma_paging_consts_properties();
    lemma_page_size_ge_base::<C>(level);
    lemma_page_size_spec_values::<C>();
    let ps = page_size::<C>(level) as int;
    let x = va_range.start - node_va;
    let y = va_range.end - node_va + ps - 1;
    lemma_div_is_ordered_by_denominator(x, 1, ps);
    lemma_div_is_ordered_by_denominator(y, 1, ps);
    lemma_div_pos_is_pos(x, ps);
    lemma_div_pos_is_pos(y, ps);
    assert(y / ps <= y / 1);
    assert(y < usize::MAX);
}

/// The child ranges `dfs_acquire_lock` recurses on are well-formed.
proof fn lemma_dfs_child_range<C: PageTableConfig>(
    level: PagingLevel,
    node_va: Vaddr,
    va_range: Range<Vaddr>,
    i: int,
)
    requires
        dfs_range_ok::<C>(level, node_va, va_range),
        level > 1,
        (va_range.start - node_va) / (page_size::<C>(level) as int) <= i < ceil_div(
            va_range.end - node_va,
            page_size::<C>(level) as int,
        ),
        i < NR_ENTRIES,
    ensures
        ({
            let ps = page_size::<C>(level) as int;
            let cva = node_va + i * ps;
            let cs = if va_range.start < cva {
                cva
            } else {
                va_range.start as int
            };
            let ce = if va_range.end < cva + ps {
                va_range.end as int
            } else {
                cva + ps
            };
            &&& cva + ps <= usize::MAX
            &&& dfs_range_ok::<C>(
                (level - 1) as PagingLevel,
                cva as Vaddr,
                (cs as Vaddr)..(ce as Vaddr),
            )
            &&& va_range.start < cva + ps
            &&& cva < va_range.end
        }),
{
    use crate::specs::mm::page_table::cursor::page_size_lemmas::*;
    use vstd::arithmetic::div_mod::*;
    C::lemma_paging_consts_properties();
    lemma_page_size_ge_base::<C>(level);
    lemma_page_size_spec_values::<C>();
    lemma_page_size_divides::<C>(level, (level + 1) as PagingLevel);
    let ps = page_size::<C>(level) as int;
    let psl = page_size::<C>((level - 1) as PagingLevel) as int;
    let psu = page_size::<C>((level + 1) as PagingLevel) as int;
    let v = node_va as int;
    let s = va_range.start as int;
    let e = va_range.end as int;
    let cva = v + i * ps;
    lemma_fundamental_div_mod(s - v, ps);
    lemma_fundamental_div_mod(e - v + ps - 1, ps);
    let q1 = (s - v) / ps;
    let q2 = (e - v + ps - 1) / ps;
    assert(s < cva + ps && cva < e) by (nonlinear_arith)
        requires
            s - v == ps * q1 + (s - v) % ps,
            0 <= (s - v) % ps < ps,
            e - v + ps - 1 == ps * q2 + (e - v + ps - 1) % ps,
            0 <= (e - v + ps - 1) % ps < ps,
            q1 <= i < q2,
            cva == v + i * ps,
            ps > 0,
    ;
    lemma_fundamental_div_mod(v, psu);
    lemma_fundamental_div_mod(psu, ps);
    assert(cva % ps == 0) by {
        let k = v / psu;
        let m = psu / ps;
        assert(cva == (m * k + i) * ps) by (nonlinear_arith)
            requires
                v == psu * k + v % psu,
                v % psu == 0,
                psu == ps * m + psu % ps,
                psu % ps == 0,
                cva == v + i * ps,
        ;
        lemma_mod_multiples_basic(m * k + i, ps);
    }
}

/// The cursor's lock invariant, for the children of a node at `path`, gives
/// [`dfs_held_below`] over any part of the cursor's range within the node: the
/// nodes there overlap the range, so the cursor holds their cells.
proof fn lemma_held_below_from_unlocked<'rcu, C: PageTableConfig>(
    t: OwnerSubtree<C>,
    path: TreePath<NR_ENTRIES>,
    guards: Guards,
    cells: Map<usize, PtLockCell>,
    barrier: Range<Vaddr>,
    node_va: Vaddr,
    va_range: Range<Vaddr>,
)
    requires
        PageTableOwner(t).pt_inv(),
        pt_complete_in_range(
            t,
            node_va as int,
            va_range.start as int,
            va_range.end as int,
            (INC_LEVELS - t.level()) as nat,
        ),
        t.value().is_node(),
        t.value().path == path,
        path.inv(),
        path.len() == t.level(),
        t.value().node().level() + path.len() + 1 == INC_LEVELS,
        forall|i: int|
            0 <= i < NR_ENTRIES && #[trigger] t.has_child(i) ==> t.child(i).subtree_satisfies(
                path.push_tail(i),
                CursorOwner::<'rcu, C>::node_unlocked(guards, barrier),
            ),
        guards.cells_wf(cells),
        dfs_range_ok::<C>(t.value().node().level(), node_va, va_range),
        node_va == vaddr_of::<C>(path),
        barrier.start <= va_range.start,
        va_range.end <= barrier.end,
    ensures
        dfs_held_below(
            t,
            cells,
            node_va as int,
            va_range.start as int,
            va_range.end as int,
            (INC_LEVELS - t.level()) as nat,
        ),
    decreases INC_LEVELS - t.level(),
{
    let depth = (INC_LEVELS - t.level()) as nat;
    let level = t.value().node().level();
    let f = CursorOwner::<'rcu, C>::node_unlocked(guards, barrier);
    C::lemma_paging_consts_properties();
    assert(<EntryOwner<C> as TreeNodeValue<INC_LEVELS>>::la_inv(t.value(), t.level()));
    if depth > 0 && level > 1 {
        let ps = page_size::<C>(level) as int;
        assert forall|i: int|
            #![trigger t.child(i)]
            0 <= i < NR_ENTRIES && (va_range.start - node_va) / ps <= i < ceil_div(
                va_range.end - node_va,
                ps,
            ) && t.child(i).value().is_node() implies {
            let cva = node_va + i * ps;
            &&& node_cell_held(t.child(i).value().node(), cells)
            &&& dfs_held_below(
                t.child(i),
                cells,
                cva,
                if va_range.start < cva {
                    cva
                } else {
                    va_range.start as int
                },
                if va_range.end < cva + ps {
                    va_range.end as int
                } else {
                    cva + ps
                },
                (depth - 1) as nat,
            )
        } by {
            lemma_pt_complete_in_range_unroll(
                t,
                node_va as int,
                va_range.start as int,
                va_range.end as int,
                i,
            );
            lemma_dfs_child_range::<C>(level, node_va, va_range, i);
            let c = t.child(i);
            let pi = path.push_tail(i);
            let cva = node_va + i * ps;
            let cs = if va_range.start < cva {
                cva
            } else {
                va_range.start as int
            };
            let ce = if va_range.end < cva + ps {
                va_range.end as int
            } else {
                cva + ps
            };
            path.lemma_push_tail_preserves_inv(i);
            path.lemma_push_tail_len(i);
            // The child's VA range starts at `cva`.
            PageTableOwner::<C>::lemma_vaddr_push_tail_eq(path, i);
            lemma_vaddr_of_eq_int::<C>(path);
            lemma_vaddr_of_eq_int::<C>(pi);
            assert(vaddr_of::<C>(pi) == cva);
            // It overlaps the cursor's range, so the cursor holds its cell.
            assert(page_size::<C>(level) == page_size::<C>(level));
            assert(CursorOwner::<'rcu, C>::overlaps_barrier(c.value(), pi, barrier));
            assert(f(c.value(), pi));
            c.value().node().lemma_held_cell(guards, cells);
            assert forall|j: int| 0 <= j < NR_ENTRIES && #[trigger] c.has_child(j) implies c.child(
                j,
            ).subtree_satisfies(pi.push_tail(j), f) by {
                c.lemma_subtree_satisfies_unroll_once(pi, f, j);
            }
            lemma_held_below_from_unlocked(
                c,
                pi,
                guards,
                cells,
                barrier,
                cva as Vaddr,
                (cs as Vaddr)..(ce as Vaddr),
            );
        }
    }
}

/// The address of the cursor's guard node is the cursor's `prefix`.
proof fn lemma_guard_node_vaddr<'rcu, C: PageTableConfig>(owner: CursorOwner<'rcu, C>)
    requires
        owner.inv(),
        owner.level <= owner.guard_level,
    ensures
        vaddr_of::<C>(owner.continuations[owner.guard_level - 1].path()) == owner.prefix,
{
    C::lemma_paging_consts_properties();
    owner.lemma_locked_range_span();
    owner.lemma_inv_continuation(owner.guard_level - 1);
    let gp = owner.continuations[owner.guard_level - 1].path();
    assert(gp.len() == C::NR_LEVELS - owner.guard_level);
    assert forall|k: int| 0 <= k < gp.len() implies #[trigger] gp[k] == pte_index_spec::<C>(
        owner.prefix,
        (C::NR_LEVELS - k) as PagingLevel,
    ) by {
        lemma_pte_index_bound::<C>(owner.prefix, (C::NR_LEVELS - k) as PagingLevel);
    };
    lemma_vaddr_path_aligned::<C>(gp, owner.prefix);
    lemma_vaddr_of_eq_int::<C>(gp);
    lemma_page_size_ge_base::<C>((owner.guard_level + 1) as PagingLevel);
    lemma_nat_align_down_sound(
        owner.prefix as nat,
        page_size::<C>((owner.guard_level + 1) as PagingLevel) as nat,
    );
}

/// Acquires the locks for the given range in the sub-tree rooted at the node.
///
/// `cur_node_va` must be the virtual address of the `cur_node`. The `va_range`
/// must be within the range of the `cur_node`. The range must not be empty.
///
/// The function will forget all the [`PageTableGuard`] objects in the sub-tree.
///
/// # Verified Properties
/// ## Preconditions
/// - `subtree` is the owner of the sub-tree rooted at `cur_node`, sound with
///   respect to `regions`. No node strictly below its root has a live guard,
///   or is held by this thread.
/// - The root is locked: its cell is in `cells` ([`node_cell_ok`]), which are
///   the cells this thread holds ([`Guards::cells_wf`]).
/// - The range is within the node's range (see [`dfs_range_ok`]).
/// ## Postconditions
/// - Every page-table node below the root that overlaps the range has its lock
///   cell in `cells` ([`dfs_locked_below`]); the cells come from the nodes'
///   locks. Together with the owner tree they form a well-formed held tree,
///   complete over the range ([`dfs_held_wf`]).
/// - Only cells of nodes in the subtree are added, and they are recorded as
///   held. The child guards are forgotten, so `guards.guards` is unchanged.
/// - The page table tree itself is unchanged: it does not hold the cells.
///
/// [`flat_tree`]: vstd_extra::resource::flat_tree
#[verus_spec(
    with Tracked(subtree): Tracked<&OwnerSubtree<C>>,
        Tracked(cells): Tracked<&mut Map<usize, PtLockCell>>,
        Tracked(guards): Tracked<&mut Guards>,
        Tracked(regions): Tracked<&mut MetaRegionOwners>
    requires
        PageTableOwner(*subtree).pt_inv(),
        pt_complete_in_range(
            *subtree,
            cur_node_va as int,
            va_range.start as int,
            va_range.end as int,
            (INC_LEVELS - subtree.level()) as nat,
        ),
        PageTableOwner(*subtree).metaregion_sound(*old(regions)),
        subtree.value().is_node(),
        subtree.value().path.len() == subtree.level(),
        node_cell_ok(subtree.value().node(), *old(cells)),
        old(guards).cells_wf(*old(cells)),
        subtree.value().node().relate_guard(*old(cur_node)),
        children_unguarded(*subtree, *old(guards)),
        dfs_range_ok::<C>(subtree.value().node().level(), cur_node_va, va_range),
        // Borrowed (shared) entries only occur at the top level, and the range
        // stays clear of them.
        forall|i: int| 0 <= i < NR_ENTRIES && subtree.has_child(i) ==> !(#[trigger] subtree.child(i)).value().is_borrowed()
            || !(idx_range_spec::<C>(subtree.value().node().level(), cur_node_va, va_range.start, va_range.end).0 <= i
                < idx_range_spec::<C>(subtree.value().node().level(), cur_node_va, va_range.start, va_range.end).1),
        old(regions).inv(),
    ensures
        PageTableOwner(*subtree).metaregion_sound(*final(regions)),
        dfs_locked_below(
            *subtree,
            *final(cells),
            cur_node_va as int,
            va_range.start as int,
            va_range.end as int,
            (INC_LEVELS - subtree.level()) as nat,
        ),
        dfs_held_wf(*subtree, *final(cells), cur_node_va, va_range),
        cells_extend(*old(cells), *final(cells)),
        forall|a: usize|
            #[trigger] final(cells).contains_key(a) && !old(cells).contains_key(a) ==> addr_under::<C>(
                *old(regions),
                a,
                subtree.value().path,
            ),
        final(guards).cells_wf(*final(cells)),
        final(guards).guards == old(guards).guards,
        *final(cur_node) == *old(cur_node),
        final(regions).inv(),
        final(regions).slot_owners == old(regions).slot_owners,
        final(regions).slots == old(regions).slots,
        final(regions).parentage == old(regions).parentage,
)]
#[verifier::spinoff_prover]
#[verifier::exec_allows_no_decreases_clause]
#[verifier::loop_isolation(false)]
fn dfs_acquire_lock<'rcu, C: PageTableConfig>(
    guard: &'rcu dyn InAtomicMode,
    cur_node: &mut PageTableGuard<'rcu, C>,
    cur_node_va: Vaddr,
    va_range: Range<Vaddr>,
) {
    let ghost root = subtree.value();
    let ghost root_addr = root.node().slot_vaddr();
    proof {
        C::lemma_paging_consts_properties();
        assert(regions.contains(root.node().slot_index));
        PageTableOwner::<C>::lemma_pt_inv_implies_path_correct(*subtree, root.path);
    }
    let cur_level = {
        let tracked node_owner = subtree.tracked_borrow_value().tracked_borrow_node();
        #[verus_spec(with Tracked(Some(regions.tracked_borrow_slot_owner(cur_node.inner.start_paddr_spec()).metadata_perm.tracked_borrow())))]
        cur_node.level()
    };
    if cur_level == 1 {
        proof {
            lemma_dfs_held_wf(*subtree, *cells, *regions, cur_node_va, va_range);
        }
        return;
    }
    let idx_range = dfs_get_idx_range::<C>(cur_level, cur_node_va, &va_range);
    let ghost s0 = idx_range.start as int;
    let ghost e0 = idx_range.end as int;
    let ghost ps = page_size::<C>(cur_level) as int;
    proof {
        lemma_idx_range_spec_exact::<C>(cur_level, cur_node_va, va_range);
    }
    let ghost depth = (INC_LEVELS - subtree.level()) as nat;
    let ghost guards0 = *guards;
    let ghost regions0 = *regions;
    let ghost cells0 = *cells;
    let ghost f_sound = PageTableOwner::<C>::metaregion_sound_pred(regions0);
    let ghost f_path = PageTableOwner::<C>::path_correct_pred();
    for i in idx_range
        invariant
            s0 <= i <= e0 <= NR_ENTRIES,
            cur_level == root.node().level(),
            ps == page_size::<C>(cur_level) as int,
            depth == INC_LEVELS - subtree.level(),
            root == subtree.value(),
            root_addr == root.node().slot_vaddr(),
            PageTableOwner(*subtree).pt_inv(),
            pt_complete_in_range(
                *subtree,
                cur_node_va as int,
                va_range.start as int,
                va_range.end as int,
                depth,
            ),
            PageTableOwner(*subtree).metaregion_sound(*regions),
            subtree.subtree_satisfies(root.path, f_path),
            f_sound == PageTableOwner::<C>::metaregion_sound_pred(regions0),
            f_path == PageTableOwner::<C>::path_correct_pred(),
            *cur_node == *old(cur_node),
            guards.guards == guards0.guards,
            guards0 == *old(guards),
            regions0 == *old(regions),
            cells0 == *old(cells),
            regions.inv(),
            regions.slot_owners == regions0.slot_owners,
            regions.slots == regions0.slots,
            regions.parentage == regions0.parentage,
            guards.cells_wf(*cells),
            cells_extend(cells0, *cells),
            forall|a: usize| #[trigger]
                cells.contains_key(a) && !cells0.contains_key(a) ==> addr_under::<C>(
                    regions0,
                    a,
                    root.path,
                ),
            node_cell_ok(root.node(), *cells),
            // The children not visited yet are untouched.
            forall|j: int|
                #![trigger subtree.child(j)]
                i <= j < NR_ENTRIES && subtree.has_child(j) ==> subtree.child(j).subtree_satisfies(
                    root.path.push_tail(j),
                    node_unguarded::<C>(*guards),
                ),
            forall|j: int|
                #![trigger subtree.child(j)]
                s0 <= j < i && subtree.child(j).value().is_node() ==> {
                    let cva = cur_node_va + j * ps;
                    &&& node_cell_ok(subtree.child(j).value().node(), *cells)
                    &&& dfs_locked_below(
                        subtree.child(j),
                        *cells,
                        cva,
                        if va_range.start < cva {
                            cva
                        } else {
                            va_range.start as int
                        },
                        if va_range.end < cva + ps {
                            va_range.end as int
                        } else {
                            cva + ps
                        },
                        (depth - 1) as nat,
                    )
                },
    {
        let ghost regions_i = *regions;
        proof {
            lemma_pt_complete_in_range_unroll(
                *subtree,
                cur_node_va as int,
                va_range.start as int,
                va_range.end as int,
                i as int,
            );
            subtree.lemma_subtree_satisfies_unroll_once(
                root.path,
                PageTableOwner::<C>::metaregion_sound_pred(*regions),
                i as int,
            );
        }
        let ghost child0 = subtree.child(i as int);
        let child = {
            let tracked parent_owner = subtree.tracked_borrow_value().tracked_borrow_node();
            let tracked child_owner = subtree.tracked_borrow_child(i as int).tracked_borrow_value();
            let tracked parent_cell = cells.tracked_borrow(root_addr);
            #[verus_spec(with Tracked(parent_owner), Tracked(child_owner), Tracked(&*regions),
                Tracked(&parent_cell.tracked_borrow_value().ptes))]
            cur_node.entry(i)
        };
        let child_ref = {
            let tracked parent_owner = subtree.tracked_borrow_value().tracked_borrow_node();
            let tracked child_owner = subtree.tracked_borrow_child(i as int).tracked_borrow_value();
            #[verus_spec(with Tracked(child_owner), Tracked(regions.tracked_borrow_slot_owner(child.node.inner.start_paddr_spec()).metadata_perm.tracked_borrow()), Tracked(&*regions))]
            child.to_ref()
        };
        proof {
            PageTableOwner::<C>::lemma_metaregion_sound_preserved_slot_owners_eq_subtree(
                *subtree,
                root.path,
                regions_i,
                *regions,
            );
        }
        match child_ref {
            ChildRef::PageTable(pt) => {
                let ghost regions1 = *regions;
                let ghost guards_i = *guards;
                let ghost cells_i = *cells;
                let ghost path_i = root.path.push_tail(i as int);
                let ghost child_addr = child0.value().node().slot_vaddr();
                proof {
                    subtree.lemma_subtree_satisfies_unroll_once(root.path, f_path, i as int);
                    root.path.lemma_push_tail_preserves_inv(i as int);
                    assert(child0.subtree_satisfies(path_i, node_unguarded::<C>(guards_i)));
                    assert(guards_i.unlocked(child_addr));
                    assert(!guards_i.held.contains_key(child_addr));
                    assert(!cells_i.contains_key(child_addr));
                }
                proof_decl! {
                    let tracked lock_cell: PtLockCell;
                    let tracked guard_obl: DropObligation<usize>;
                }
                let mut pt_guard = {
                    let tracked child_owner = subtree.tracked_borrow_child(
                        i as int,
                    ).tracked_borrow_value().tracked_borrow_node();
                    #[verus_spec(with Tracked(child_owner), Tracked(guards), Tracked(regions.tracked_borrow_slot_owner(pt.start_paddr_spec()).metadata_perm.tracked_borrow()) => Tracked(lock_cell))]
                    pt.lock(guard)
                };
                let ghost guards1 = *guards;
                proof {
                    lemma_dfs_child_range::<C>(cur_level, cur_node_va, va_range, i as int);
                }
                let child_node_va = cur_node_va + i * page_size::<C>(cur_level);
                let child_node_va_end = child_node_va + page_size::<C>(cur_level);
                let va_start = va_range.start.max(child_node_va);
                let va_end = va_range.end.min(child_node_va_end);
                proof {
                    guard_obl = pt_guard.tracked_redeem(guards);
                    assert forall|x: usize| #[trigger]
                        guards.guards.contains(x) == guards_i.guards.contains(x) by {
                        if guards_i.lock_held(x) {
                            assert(guards1.lock_held(x));
                        } else {
                            assert(guards_i.unlocked(x));
                        }
                    }
                    assert(guards.guards =~= guards_i.guards);
                    guards_i.lemma_cells_wf_insert(*guards, cells_i, child_addr, lock_cell);
                    cells.tracked_insert(child_addr, lock_cell);
                    // The child's slot records the child's path.
                    assert(f_sound(child0.value(), path_i));
                    assert(child0.value().metaregion_sound(regions0));
                    let idx = frame_to_index(child0.value().meta_slot_paddr()->0);
                    assert(regions0.slot_owners[idx].paths_in_pt == set![path_i]);
                    // No node below the child is held: their slots record longer
                    // paths than the child's.
                    assert forall|j: int|
                        0 <= j < NR_ENTRIES && #[trigger] child0.has_child(j) implies child0.child(
                        j,
                    ).subtree_satisfies(path_i.push_tail(j), node_unguarded::<C>(*guards)) by {
                        child0.lemma_subtree_satisfies_unroll_once(
                            path_i,
                            node_unguarded::<C>(guards_i),
                            j,
                        );
                        child0.lemma_subtree_satisfies_unroll_once(path_i, f_sound, j);
                        child0.lemma_subtree_satisfies_unroll_once(path_i, f_path, j);
                        path_i.lemma_push_tail_preserves_inv(j);
                        path_i.lemma_push_tail_len(j);
                        assert(!PageTableOwner::<C>::is_prefix_of(path_i.push_tail(j), path_i));
                        PageTableOwner::<C>::lemma_neq_old_from_path_disjoint(
                            child0.child(j),
                            path_i.push_tail(j),
                            child0.value(),
                            regions0,
                        );
                        let g_neq = |e: EntryOwner<C>, p: TreePath<NR_ENTRIES>|
                            e.meta_slot_paddr_neq(child0.value());
                        child0.child(j).lemma_subtree_satisfies_implies_and(
                            path_i.push_tail(j),
                            node_unguarded::<C>(guards_i),
                            g_neq,
                            node_unguarded::<C>(*guards),
                        );
                    }
                    // Below the top level, no entry is borrowed.
                    assert forall|j: int|
                        0 <= j < NR_ENTRIES && child0.has_child(j) implies !(
                        #[trigger] child0.child(j)).value().is_borrowed() by {
                        PageTableOwner(child0).pt_inv_unroll_present(j);
                    }
                    assert(node_cell_ok(child0.value().node(), *cells));
                    assert(guards.cells_wf(*cells));
                }

                proof {
                    assert(va_start == (if va_range.start < child_node_va {
                        child_node_va
                    } else {
                        va_range.start
                    }));
                    assert(va_end == (if va_range.end < child_node_va_end {
                        va_range.end
                    } else {
                        child_node_va_end
                    }));
                }
                let ghost cells2 = *cells;
                let ghost guards2 = *guards;
                {
                    let tracked c = subtree.tracked_borrow_child(i as int);
                    #[verus_spec(with Tracked(c), Tracked(cells), Tracked(guards), Tracked(regions))]
                    dfs_acquire_lock(guard, &mut pt_guard, child_node_va, va_start..va_end);
                }
                proof_with!(Tracked(guard_obl));
                let _ = ManuallyDrop::new(pt_guard);
                proof {
                    PageTableOwner::<C>::lemma_metaregion_sound_preserved_slot_owners_eq_subtree(
                        *subtree,
                        root.path,
                        regions1,
                        *regions,
                    );
                    // Every cell added for the child is below the child, and so
                    // below the root.
                    assert forall|a: usize| #[trigger]
                        cells.contains_key(a) && !cells_i.contains_key(a) implies addr_under::<C>(
                        regions0,
                        a,
                        path_i,
                    ) by {
                        if !cells2.contains_key(a) {
                            assert(addr_under::<C>(regions1, a, path_i));
                        } else {
                            assert(a == child_addr);
                        }
                    }
                    assert forall|a: usize| #[trigger]
                        cells.contains_key(a) && !cells0.contains_key(a) implies addr_under::<C>(
                        regions0,
                        a,
                        root.path,
                    ) by {
                        if !cells_i.contains_key(a) {
                            assert forall|p: TreePath<NR_ENTRIES>| #[trigger]
                                regions0.slot_owners[frame_to_index(
                                    meta_to_frame(a),
                                )].paths_in_pt.contains(p) implies PageTableOwner::<
                                C,
                            >::is_prefix_of(root.path, p) by {
                                assert(PageTableOwner::<C>::is_prefix_of(path_i, p));
                                root.path.lemma_push_tail_len(i as int);
                                assert forall|k: int| 0 <= k < root.path.len() implies root.path[k]
                                    == p[k] by {
                                    root.path.lemma_push_tail_index(i as int);
                                    assert(path_i[k] == root.path[k]);
                                }
                            }
                        }
                    }
                    // The children not visited yet are still untouched.
                    assert forall|j: int|
                        #![trigger subtree.child(j)]
                        i + 1 <= j < NR_ENTRIES && subtree.has_child(j) implies subtree.child(
                        j,
                    ).subtree_satisfies(root.path.push_tail(j), node_unguarded::<C>(*guards)) by {
                        subtree.lemma_subtree_satisfies_unroll_once(root.path, f_sound, j);
                        subtree.lemma_subtree_satisfies_unroll_once(root.path, f_path, j);
                        PageTableOwner(*subtree).pt_inv_unroll_present(j);
                        root.path.lemma_push_tail_preserves_inv(j);
                        root.path.lemma_push_tail_len(i as int);
                        root.path.lemma_push_tail_len(j);
                        assert(!PageTableOwner::<C>::is_prefix_of(path_i, root.path.push_tail(j)))
                            by {
                            root.path.lemma_push_tail_index(i as int);
                            root.path.lemma_push_tail_index(j);
                            assert(path_i[root.path.len() as int] != root.path.push_tail(
                                j,
                            )[root.path.len() as int]);
                        }
                        assert forall|a: usize| #[trigger]
                            guards.held.contains_key(a) implies guards_i.held.contains_key(a)
                            || addr_under::<C>(regions0, a, path_i) by {
                            assert(cells.contains_key(a));
                            if !cells_i.contains_key(a) {
                            } else {
                                assert(guards_i.held.contains_key(a));
                            }
                        }
                        lemma_unguarded_after(
                            subtree.child(j),
                            root.path.push_tail(j),
                            guards_i,
                            *guards,
                            regions0,
                            path_i,
                        );
                    }
                    // The children visited before keep their cells.
                    assert forall|a: usize| #[trigger]
                        cells_i.contains_key(a) implies cells.contains_key(a) && cells[a]
                        == cells_i[a] by {
                        assert(cells2.contains_key(a));
                    }
                    assert(cells_extend(cells_i, *cells));
                    assert forall|j: int|
                        #![trigger subtree.child(j)]
                        s0 <= j < i + 1 && subtree.child(j).value().is_node() implies {
                        let cva = cur_node_va + j * ps;
                        &&& node_cell_ok(subtree.child(j).value().node(), *cells)
                        &&& dfs_locked_below(
                            subtree.child(j),
                            *cells,
                            cva,
                            if va_range.start < cva {
                                cva
                            } else {
                                va_range.start as int
                            },
                            if va_range.end < cva + ps {
                                va_range.end as int
                            } else {
                                cva + ps
                            },
                            (depth - 1) as nat,
                        )
                    } by {
                        let cva = cur_node_va + j * ps;
                        if j != i {
                            assert(cells_i.contains_key(
                                subtree.child(j).value().node().slot_vaddr(),
                            ));
                            lemma_dfs_locked_below_extend(
                                subtree.child(j),
                                cells_i,
                                *cells,
                                cva,
                                if va_range.start < cva {
                                    cva
                                } else {
                                    va_range.start as int
                                },
                                if va_range.end < cva + ps {
                                    va_range.end as int
                                } else {
                                    cva + ps
                                },
                                (depth - 1) as nat,
                            );
                        } else {
                            assert(cells2.contains_key(child_addr));
                        }
                    }
                    assert(cells_extend(cells0, *cells));
                    assert(cells_i.contains_key(root_addr));
                }
            },
            ChildRef::None | ChildRef::Frame(_, _, _) => {
                proof {
                    assert(!child0.value().is_node());
                }
            },
        }
    }
    proof {
        lemma_dfs_held_wf(*subtree, *cells, *regions, cur_node_va, va_range);
    }
}

/// Every page-table node below `t` whose range overlaps `[va_start, va_end)`
/// has no lock cell in `cells`: exactly the nodes `dfs_release_lock` unlocks.
pub open spec fn dfs_unlocked_below<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells: Map<usize, PtLockCell>,
    node_va: int,
    va_start: int,
    va_end: int,
    depth: nat,
) -> bool
    decreases depth,
{
    depth > 0 && t.value().is_node() && t.value().node().level() > 1 ==> {
        let ps = page_size::<C>(t.value().node().level()) as int;
        forall|i: int|
            #![trigger t.child(i)]
            0 <= i < NR_ENTRIES && (va_start - node_va) / ps <= i < ceil_div(va_end - node_va, ps)
                && t.child(i).value().is_node() ==> {
                let cva = node_va + i * ps;
                &&& !cells.contains_key(t.child(i).value().node().slot_vaddr())
                &&& dfs_unlocked_below(
                    t.child(i),
                    cells,
                    cva,
                    if va_start < cva {
                        cva
                    } else {
                        va_start
                    },
                    if va_end < cva + ps {
                        va_end
                    } else {
                        cva + ps
                    },
                    (depth - 1) as nat,
                )
            }
    }
}

/// [`dfs_unlocked_below`] survives removing cells.
proof fn lemma_dfs_unlocked_below_shrink<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    c0: Map<usize, PtLockCell>,
    c1: Map<usize, PtLockCell>,
    node_va: int,
    va_start: int,
    va_end: int,
    depth: nat,
)
    requires
        dfs_unlocked_below(t, c0, node_va, va_start, va_end, depth),
        forall|a: usize| #[trigger] c1.contains_key(a) ==> c0.contains_key(a),
    ensures
        dfs_unlocked_below(t, c1, node_va, va_start, va_end, depth),
    decreases depth,
{
    if depth > 0 && t.value().is_node() && t.value().node().level() > 1 {
        let ps = page_size::<C>(t.value().node().level()) as int;
        assert forall|i: int|
            #![trigger t.child(i)]
            0 <= i < NR_ENTRIES && (va_start - node_va) / ps <= i < ceil_div(va_end - node_va, ps)
                && t.child(i).value().is_node() implies {
            let cva = node_va + i * ps;
            &&& !c1.contains_key(t.child(i).value().node().slot_vaddr())
            &&& dfs_unlocked_below(
                t.child(i),
                c1,
                cva,
                if va_start < cva {
                    cva
                } else {
                    va_start
                },
                if va_end < cva + ps {
                    va_end
                } else {
                    cva + ps
                },
                (depth - 1) as nat,
            )
        } by {
            let cva = node_va + i * ps;
            lemma_dfs_unlocked_below_shrink(
                t.child(i),
                c0,
                c1,
                cva,
                if va_start < cva {
                    cva
                } else {
                    va_start
                },
                if va_end < cva + ps {
                    va_end
                } else {
                    cva + ps
                },
                (depth - 1) as nat,
            );
        }
    }
}




/// The held-tree property, on the cursor's own state: the owner tree plus the
/// flat arena of cells it holds, with no assembled tree in between.
///
/// A node is "grafted" when the owner has the child, it is a page table node,
/// and this thread holds its cell. The per-node obligations ([`PtBundle::inv_bundle`], [`tickets_match`],
/// [`tickets_complete`], [`tickets_from`]) all come from [`node_cell_ok`]
/// already, so what is left to say is about the *edges*: a grafted child's slot
/// holds its ticket, and parent and child answer to one parentage authority.
/// That is what makes the subtree a holder actually has a tree.
///
/// [`PtBundle::inv_bundle`]: crate::specs::mm::page_table::arena_tree::PtBundle::inv_bundle
/// [`tickets_match`]: crate::specs::mm::page_table::arena_tree::tickets_match
/// [`tickets_complete`]: crate::specs::mm::page_table::arena_tree::tickets_complete
/// [`tickets_from`]: crate::specs::mm::page_table::arena_tree::tickets_from
pub open spec fn held_grafted<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells: Map<usize, PtLockCell>,
    i: int,
) -> bool {
    &&& t.has_child(i)
    &&& t.child(i).value().is_node()
    &&& node_cell_ok(t.child(i).value().node(), cells)
}

pub open spec fn held_wf_at<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells: Map<usize, PtLockCell>,
    depth: nat,
) -> bool
    decreases depth,
{
    &&& node_cell_ok(t.value().node(), cells)
    &&& depth > 0 ==> forall|i: int|
        #![trigger t.has_child(i)]
        0 <= i < NR_ENTRIES && held_grafted(t, cells, i) ==> {
            &&& cells[t.value().node().slot_vaddr()].has_edge(i)
            &&& cells[t.child(i).value().node().slot_vaddr()].auth() == cells[t.value().node().slot_vaddr()].auth()
            &&& held_wf_at(t.child(i), cells, (depth - 1) as nat)
        }
}

/// [`held_wf_at`] over a node subtree.
pub open spec fn held_wf<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells: Map<usize, PtLockCell>,
) -> bool {
    held_wf_at(t, cells, t.value().node().level() as nat)
}

/// Within the range, the holder has grafted a child exactly where the PTE
/// model points at one, so it holds all of the range below the root. The
/// counterpart of [`dfs_locked_below`], stated on the cursor's own state.
pub open spec fn held_complete_in_range<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells: Map<usize, PtLockCell>,
    node_va: int,
    va_start: int,
    va_end: int,
    depth: nat,
) -> bool
    decreases depth,
{
    depth > 0 && t.value().is_node() && t.value().node().level() > 1 ==> {
        let ps = page_size::<C>(t.value().node().level()) as int;
        forall|i: int|
            #![trigger t.child(i)]
            0 <= i < NR_ENTRIES && (va_start - node_va) / ps <= i < ceil_div(va_end - node_va, ps)
                ==> {
                let cva = node_va + i * ps;
                &&& (cells[t.value().node().slot_vaddr()].value().child_key(i) is Some
                    <==> held_grafted(t, cells, i))
                &&& held_grafted(t, cells, i) ==> held_complete_in_range::<C>(
                    t.child(i),
                    cells,
                    cva,
                    if va_start < cva {
                        cva
                    } else {
                        va_start
                    },
                    if va_end < cva + ps {
                        va_end
                    } else {
                        cva + ps
                    },
                    (depth - 1) as nat,
                )
            }
    }
}


/// The key of a node's lock cell is the node's physical address.
proof fn lemma_cell_key<C: PageTableConfig>(
    e: EntryOwner<C>,
    cell: PtLockCell,
    regions: MetaRegionOwners,
)
    requires
        e.metaregion_sound(regions),
        e.is_node(),
        e.node().holds(cell),
    ensures
        cell.key() == meta_to_frame(e.node().slot_vaddr()),
{
    reveal(lock_key_wf);
}

/// What a node's lock cell says about child slot `i`: its PTE model points to
/// a child node exactly when the child entry is a node, and then to the
/// child's physical address.
proof fn lemma_cell_child_key<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cell: PtLockCell,
    regions: MetaRegionOwners,
    i: int,
)
    requires
        PageTableOwner(t).pt_inv(),
        t.has_child(i),
        t.value().metaregion_sound(regions),
        t.value().is_node(),
        t.value().node().holds(cell),
        0 <= i < NR_ENTRIES,
        !t.child(i).value().is_borrowed(),
    ensures
        cell.value().pt_level == t.value().node().level(),
        cell.value().child_key(i) == if t.child(i).value().is_node() {
            Some(meta_to_frame(t.child(i).value().node().slot_vaddr()))
        } else {
            None::<Paddr>
        },
{
    PageTableOwner(t).pt_inv_unroll_present(i);
    let node = t.value().node();
    reveal(PageTablePageMeta::lock_consts_wf);
    assert(cell.value().pte_auth@[i] == node.pte_view@[i]);
    if t.child(i).value().is_node() {
        assert(t.child(i).value().node().inv());
    }
}

/// The cursor's own state is a well-formed held tree: every node it holds has
/// its cell, and every grafted edge is ticketed under one authority.
///
/// Proved over the owner tree and the cells it holds, with no assembled tree
/// in between.
pub proof fn lemma_held_wf<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells: Map<usize, PtLockCell>,
    regions: MetaRegionOwners,
    depth: nat,
)
    requires
        PageTableOwner(t).pt_inv(),
        PageTableOwner(t).metaregion_sound(regions),
        t.value().is_node(),
        node_cell_ok(t.value().node(), cells),
        depth == t.value().node().level(),
    ensures
        held_wf_at(t, cells, depth),
    decreases depth,
{
    let node = t.value().node();
    let cell = cells[node.slot_vaddr()];
    assert(<EntryOwner<C> as TreeNodeValue<INC_LEVELS>>::la_inv(t.value(), t.level()));
    assert(t.value().metaregion_sound(regions));
    reveal(PageTablePageMeta::lock_consts_wf);
    node.lemma_holds_inv_bundle(cell);
    assert forall|i: int|
        #![trigger t.has_child(i)]
        0 <= i < NR_ENTRIES && held_grafted(t, cells, i) implies {
        &&& cell.has_edge(i)
        &&& cells[t.child(i).value().node().slot_vaddr()].auth() == cell.auth()
        &&& held_wf_at(t.child(i), cells, (depth - 1) as nat)
    } by {
        PageTableOwner(t).pt_inv_unroll_present(i);
        t.lemma_subtree_satisfies_unroll_once(
            t.value().path,
            PageTableOwner::<C>::metaregion_sound_pred(regions),
            i,
        );
        let c = t.child(i);
        assert(c.value().node().inv());
        lemma_cell_child_key(t, cell, regions, i);
        lemma_cell_key(c.value(), cells[c.value().node().slot_vaddr()], regions);
        lemma_held_wf(c, cells, regions, (depth - 1) as nat);
    }
}

/// The cursor holds all of its range.
pub proof fn lemma_held_complete<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells: Map<usize, PtLockCell>,
    regions: MetaRegionOwners,
    depth: nat,
    node_va: int,
    va_start: int,
    va_end: int,
)
    requires
        PageTableOwner(t).pt_inv(),
        pt_complete_in_range(t, node_va, va_start, va_end, (INC_LEVELS - t.level()) as nat),
        PageTableOwner(t).metaregion_sound(regions),
        t.value().is_node(),
        node_cell_ok(t.value().node(), cells),
        depth == t.value().node().level(),
        dfs_locked_below(t, cells, node_va, va_start, va_end, (INC_LEVELS - t.level()) as nat),
        forall|i: int|
            0 <= i < NR_ENTRIES && t.has_child(i) ==> !(#[trigger] t.child(i)).value().is_borrowed() || !((va_start
                - node_va) / (page_size::<C>(t.value().node().level()) as int) <= i < ceil_div(
                va_end - node_va,
                page_size::<C>(t.value().node().level()) as int,
            )),
    ensures
        held_complete_in_range::<C>(t, cells, node_va, va_start, va_end, depth),
    decreases depth,
{
    let node = t.value().node();
    let cell = cells[node.slot_vaddr()];
    assert(<EntryOwner<C> as TreeNodeValue<INC_LEVELS>>::la_inv(t.value(), t.level()));
    assert(t.value().metaregion_sound(regions));
    reveal(PageTablePageMeta::lock_consts_wf);
    assert(depth > 0);
    assert(held_complete_in_range::<C>(t, cells, node_va, va_start, va_end, depth)) by {
    reveal_with_fuel(held_complete_in_range, 2);
    if node.level() > 1 {
        let ps = page_size::<C>(node.level()) as int;
        assert forall|i: int|
            #![trigger t.child(i)]
            0 <= i < NR_ENTRIES && (va_start - node_va) / ps <= i < ceil_div(
                va_end - node_va,
                ps,
            ) implies {
            let cva = node_va + i * ps;
            &&& (cell.value().child_key(i) is Some <==> held_grafted(t, cells, i))
            &&& held_grafted(t, cells, i) ==> held_complete_in_range::<C>(
                t.child(i),
                cells,
                cva,
                if va_start < cva {
                    cva
                } else {
                    va_start
                },
                if va_end < cva + ps {
                    va_end
                } else {
                    cva + ps
                },
                (depth - 1) as nat,
            )
        } by {
            lemma_pt_complete_in_range_unroll(t, node_va, va_start, va_end, i);
            t.lemma_subtree_satisfies_unroll_once(
                t.value().path,
                PageTableOwner::<C>::metaregion_sound_pred(regions),
                i,
            );
            let c = t.child(i);
            lemma_cell_child_key(t, cell, regions, i);
            if c.value().is_node() {
                let cva = node_va + i * ps;
                assert(c.value().node().inv());
                assert(node_cell_ok(c.value().node(), cells));
                let cs = if va_start < cva {
                    cva
                } else {
                    va_start
                };
                let ce = if va_end < cva + ps {
                    va_end
                } else {
                    cva + ps
                };
                let cps = page_size::<C>(c.value().node().level()) as int;
                assert forall|j: int|
                    0 <= j < NR_ENTRIES && c.has_child(j) implies !(#[trigger] c.child(
                    j,
                )).value().is_borrowed() || !((cs - cva) / cps <= j < ceil_div(ce - cva, cps)) by {
                    PageTableOwner(c).pt_inv_unroll_present(j);
                }
                lemma_held_complete(
                    c,
                    cells,
                    regions,
                    (depth - 1) as nat,
                    cva,
                    if va_start < cva {
                        cva
                    } else {
                        va_start
                    },
                    if va_end < cva + ps {
                        va_end
                    } else {
                        cva + ps
                    },
                );
            }
        }
    }
    }
}



/// [`dfs_acquire_lock`]'s postcondition, on the cursor's own state: if the root
/// is locked, the owner tree plus the cells this thread holds form a
/// well-formed held tree, complete over the range.
pub open spec fn dfs_held_wf<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells: Map<usize, PtLockCell>,
    node_va: Vaddr,
    va_range: Range<Vaddr>,
) -> bool {
    node_cell_ok(t.value().node(), cells) ==> {
        &&& held_wf(t, cells)
        &&& held_complete_in_range::<C>(
            t,
            cells,
            node_va as int,
            va_range.start as int,
            va_range.end as int,
            t.value().node().level() as nat,
        )
    }
}

proof fn lemma_dfs_held_wf<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells: Map<usize, PtLockCell>,
    regions: MetaRegionOwners,
    node_va: Vaddr,
    va_range: Range<Vaddr>,
)
    requires
        PageTableOwner(t).pt_inv(),
        pt_complete_in_range(
            t,
            node_va as int,
            va_range.start as int,
            va_range.end as int,
            (INC_LEVELS - t.level()) as nat,
        ),
        PageTableOwner(t).metaregion_sound(regions),
        t.value().is_node(),
        dfs_range_ok::<C>(t.value().node().level(), node_va, va_range),
        dfs_locked_below(
            t,
            cells,
            node_va as int,
            va_range.start as int,
            va_range.end as int,
            (INC_LEVELS - t.level()) as nat,
        ),
        forall|i: int|
            0 <= i < NR_ENTRIES && t.has_child(i) ==> !(#[trigger] t.child(i)).value().is_borrowed() || !(
            idx_range_spec::<C>(t.value().node().level(), node_va, va_range.start, va_range.end).0
                <= i < idx_range_spec::<C>(
                t.value().node().level(),
                node_va,
                va_range.start,
                va_range.end,
            ).1),
    ensures
        dfs_held_wf(t, cells, node_va, va_range),
{
    if node_cell_ok(t.value().node(), cells) {
        let depth = t.value().node().level() as nat;
        lemma_idx_range_spec_exact::<C>(t.value().node().level(), node_va, va_range);
        lemma_held_wf(t, cells, regions, depth);
        lemma_held_complete(
            t,
            cells,
            regions,
            depth,
            node_va as int,
            va_range.start as int,
            va_range.end as int,
        );
    }
}



/// A node has no live guard. (Unlike [`node_unguarded`], it may be held.)
pub open spec fn node_no_guard<C: PageTableConfig>(guards: Guards) -> spec_fn(
    EntryOwner<C>,
    TreePath<NR_ENTRIES>,
) -> bool {
    |e: EntryOwner<C>, p: TreePath<NR_ENTRIES>|
        e.is_node() ==> guards.unlocked(e.node().slot_vaddr())
}

/// No node strictly below the root of `t` has a live guard.
pub open spec fn children_no_guard<C: PageTableConfig>(t: OwnerSubtree<C>, guards: Guards) -> bool {
    forall|i: int|
        0 <= i < NR_ENTRIES && #[trigger] t.has_child(i) ==> t.child(i).subtree_satisfies(
            t.value().path.push_tail(i),
            node_no_guard::<C>(guards),
        )
}

/// Releases the locks for the given range in the sub-tree rooted at the node.
///
/// # Safety
///
/// The caller must ensure that the nodes in the specified sub-tree are locked
/// and all guards are forgotten.
///
/// # Verified Properties
/// ## Preconditions
/// - `subtree` is the owner of the sub-tree rooted at `cur_node`, sound with
///   respect to `regions`, and no node strictly below its root has a live guard.
/// - The root and every page-table node below it that overlaps the range have
///   their lock cells in `cells` ([`node_cell_held`], [`dfs_held_below`]), as
///   [`dfs_acquire_lock`] left them; `cells` are the cells this thread holds.
/// - `cur_node` has been redeemed from the [`Guards`] ledger: `obl` is its drop
///   obligation.
/// - The range is within the node's range (see [`dfs_range_ok`]).
/// ## Postconditions
/// - The root and every page-table node below it that overlaps the range have
///   returned their cells to their locks ([`dfs_unlocked_below`]); the cells are
///   no longer held.
/// - Only cells of nodes in the subtree are removed. The guards made for the
///   children are redeemed, so `guards.guards` is unchanged.
#[verus_spec(
    with Tracked(subtree): Tracked<&OwnerSubtree<C>>,
        Tracked(cells): Tracked<&mut Map<usize, PtLockCell>>,
        Tracked(guards): Tracked<&mut Guards>,
        Tracked(regions): Tracked<&mut MetaRegionOwners>,
        Tracked(obl): Tracked<DropObligation<usize>>
    requires
        PageTableOwner(*subtree).pt_inv(),
        pt_complete_in_range(
            *subtree,
            cur_node_va as int,
            va_range.start as int,
            va_range.end as int,
            (INC_LEVELS - subtree.level()) as nat,
        ),
        PageTableOwner(*subtree).metaregion_sound(*old(regions)),
        subtree.value().is_node(),
        subtree.value().path.len() == subtree.level(),
        node_cell_held(subtree.value().node(), *old(cells)),
        old(guards).cells_wf(*old(cells)),
        subtree.value().node().relate_guard(cur_node),
        obl.value() == subtree.value().node().slot_vaddr(),
        children_no_guard(*subtree, *old(guards)),
        dfs_range_ok::<C>(subtree.value().node().level(), cur_node_va, va_range),
        // Borrowed (shared) entries only occur at the top level, and the range
        // stays clear of them.
        forall|i: int| 0 <= i < NR_ENTRIES && subtree.has_child(i) ==> !(#[trigger] subtree.child(i)).value().is_borrowed()
            || !(idx_range_spec::<C>(subtree.value().node().level(), cur_node_va, va_range.start, va_range.end).0 <= i
                < idx_range_spec::<C>(subtree.value().node().level(), cur_node_va, va_range.start, va_range.end).1),
        dfs_held_below(
            *subtree,
            *old(cells),
            cur_node_va as int,
            va_range.start as int,
            va_range.end as int,
            (INC_LEVELS - subtree.level()) as nat,
        ),
        old(regions).inv(),
    ensures
        PageTableOwner(*subtree).metaregion_sound(*final(regions)),
        !final(cells).contains_key(subtree.value().node().slot_vaddr()),
        dfs_unlocked_below(
            *subtree,
            *final(cells),
            cur_node_va as int,
            va_range.start as int,
            va_range.end as int,
            (INC_LEVELS - subtree.level()) as nat,
        ),
        forall|a: usize|
            #[trigger] final(cells).contains_key(a) ==> old(cells).contains_key(a)
                && final(cells)[a] == old(cells)[a],
        forall|a: usize|
            #[trigger] old(cells).contains_key(a) && !final(cells).contains_key(a) ==> addr_under::<C>(
                *old(regions),
                a,
                subtree.value().path,
            ),
        final(guards).cells_wf(*final(cells)),
        final(guards).guards == old(guards).guards,
        final(regions).inv(),
        final(regions).slot_owners == old(regions).slot_owners,
        final(regions).slots == old(regions).slots,
        final(regions).parentage == old(regions).parentage,
)]
#[verifier::spinoff_prover]
#[verifier::exec_allows_no_decreases_clause]
#[verifier::loop_isolation(false)]
unsafe fn dfs_release_lock<'rcu, C: PageTableConfig>(
    guard: &'rcu dyn InAtomicMode,
    mut cur_node: PageTableGuard<'rcu, C>,
    cur_node_va: Vaddr,
    va_range: Range<Vaddr>,
) {
    let ghost root = subtree.value();
    let ghost root_addr = root.node().slot_vaddr();
    let ghost f_sound0 = PageTableOwner::<C>::metaregion_sound_pred(*old(regions));
    let ghost f_path = PageTableOwner::<C>::path_correct_pred();
    proof {
        C::lemma_paging_consts_properties();
        assert(regions.contains(root.node().slot_index));
        PageTableOwner::<C>::lemma_pt_inv_implies_path_correct(*subtree, root.path);
        // The root's slot records the root's path, so the root is below it.
        assert(root.metaregion_sound(*old(regions)));
        let idx = frame_to_index(root.meta_slot_paddr()->0);
        assert(old(regions).slot_owners[idx].paths_in_pt == set![root.path]);
        assert(addr_under::<C>(*old(regions), root_addr, root.path));
    }
    let cur_level = {
        let tracked node_owner = subtree.tracked_borrow_value().tracked_borrow_node();
        #[verus_spec(with Tracked(Some(regions.tracked_borrow_slot_owner(cur_node.inner.start_paddr_spec()).metadata_perm.tracked_borrow())))]
        cur_node.level()
    };
    let ghost depth = (INC_LEVELS - subtree.level()) as nat;
    let ghost guards0 = *guards;
    let ghost regions0 = *regions;
    let ghost cells0 = *cells;
    if cur_level > 1 {
        let idx_range = dfs_get_idx_range::<C>(cur_level, cur_node_va, &va_range);
        let ghost s0 = idx_range.start as int;
        let ghost e0 = idx_range.end as int;
        let ghost ps = page_size::<C>(cur_level) as int;
        proof {
            lemma_idx_range_spec_exact::<C>(cur_level, cur_node_va, va_range);
        }
        let start = idx_range.start;
        // `for i in idx_range.rev()` upstream.
        let mut i = idx_range.end;
        while i > start
            invariant
                s0 <= i <= e0 <= NR_ENTRIES,
                start == s0,
                root.node().relate_guard(cur_node),
                cur_level == root.node().level(),
                cur_level > 1,
                ps == page_size::<C>(cur_level) as int,
                depth == INC_LEVELS - subtree.level(),
                root == subtree.value(),
                root_addr == root.node().slot_vaddr(),
                PageTableOwner(*subtree).pt_inv(),
                pt_complete_in_range(
                    *subtree,
                    cur_node_va as int,
                    va_range.start as int,
                    va_range.end as int,
                    (INC_LEVELS - subtree.level()) as nat,
                ),
                PageTableOwner(*subtree).metaregion_sound(*regions),
                subtree.subtree_satisfies(root.path, f_path),
                f_sound0 == PageTableOwner::<C>::metaregion_sound_pred(regions0),
                f_path == PageTableOwner::<C>::path_correct_pred(),
                guards.guards == guards0.guards,
                guards0 == *old(guards),
                regions0 == *old(regions),
                cells0 == *old(cells),
                regions.inv(),
                regions.slot_owners == regions0.slot_owners,
                regions.slots == regions0.slots,
                regions.parentage == regions0.parentage,
                guards.cells_wf(*cells),
                forall|a: usize| #[trigger]
                    cells.contains_key(a) ==> cells0.contains_key(a) && cells[a] == cells0[a],
                forall|a: usize| #[trigger]
                    cells0.contains_key(a) && !cells.contains_key(a) ==> addr_under::<C>(
                        regions0,
                        a,
                        root.path,
                    ),
                node_cell_held(root.node(), *cells),
                forall|j: int|
                    #![trigger subtree.child(j)]
                    s0 <= j < i && subtree.child(j).value().is_node() ==> {
                        let cva = cur_node_va + j * ps;
                        &&& node_cell_held(subtree.child(j).value().node(), *cells)
                        &&& dfs_held_below(
                            subtree.child(j),
                            *cells,
                            cva,
                            if va_range.start < cva {
                                cva
                            } else {
                                va_range.start as int
                            },
                            if va_range.end < cva + ps {
                                va_range.end as int
                            } else {
                                cva + ps
                            },
                            (depth - 1) as nat,
                        )
                    },
                forall|j: int|
                    #![trigger subtree.child(j)]
                    i <= j < e0 && subtree.child(j).value().is_node() ==> {
                        let cva = cur_node_va + j * ps;
                        &&& !cells.contains_key(subtree.child(j).value().node().slot_vaddr())
                        &&& dfs_unlocked_below(
                            subtree.child(j),
                            *cells,
                            cva,
                            if va_range.start < cva {
                                cva
                            } else {
                                va_range.start as int
                            },
                            if va_range.end < cva + ps {
                                va_range.end as int
                            } else {
                                cva + ps
                            },
                            (depth - 1) as nat,
                        )
                    },
            decreases i,
        {
            i = i - 1;
            let ghost regions_i = *regions;
            proof {
                lemma_pt_complete_in_range_unroll(
                    *subtree,
                    cur_node_va as int,
                    va_range.start as int,
                    va_range.end as int,
                    i as int,
                );
                subtree.lemma_subtree_satisfies_unroll_once(
                    root.path,
                    PageTableOwner::<C>::metaregion_sound_pred(*regions),
                    i as int,
                );
            }
            let ghost child0 = subtree.child(i as int);
            let child = {
                let tracked parent_owner = subtree.tracked_borrow_value().tracked_borrow_node();
                let tracked child_owner = subtree.tracked_borrow_child(
                    i as int,
                ).tracked_borrow_value();
                let tracked parent_cell = cells.tracked_borrow(root_addr);
                proof {
                    parent_owner.tracked_lemma_holds(parent_cell);
                }
                #[verus_spec(with Tracked(parent_owner), Tracked(child_owner), Tracked(&*regions),
                    Tracked(&parent_cell.tracked_borrow_value().ptes))]
                cur_node.entry(i)
            };
            let child_ref = {
                let tracked parent_owner = subtree.tracked_borrow_value().tracked_borrow_node();
                let tracked child_owner = subtree.tracked_borrow_child(
                    i as int,
                ).tracked_borrow_value();
                #[verus_spec(with Tracked(child_owner), Tracked(regions.tracked_borrow_slot_owner(child.node.inner.start_paddr_spec()).metadata_perm.tracked_borrow()), Tracked(&*regions))]
                child.to_ref()
            };
            proof {
                PageTableOwner::<C>::lemma_metaregion_sound_preserved_slot_owners_eq_subtree(
                    *subtree,
                    root.path,
                    regions_i,
                    *regions,
                );
            }
            match child_ref {
                ChildRef::PageTable(pt) => {
                    let ghost regions1 = *regions;
                    let ghost guards_i = *guards;
                    let ghost cells_i = *cells;
                    let ghost path_i = root.path.push_tail(i as int);
                    proof {
                        subtree.lemma_subtree_satisfies_unroll_once(root.path, f_path, i as int);
                        assert(child0.subtree_satisfies(path_i, node_no_guard::<C>(guards0)));
                        root.path.lemma_push_tail_preserves_inv(i as int);
                        assert(guards_i.unlocked(child0.value().node().slot_vaddr()));
                        lemma_dfs_child_range::<C>(cur_level, cur_node_va, va_range, i as int);
                    }
                    proof_decl! {
                        let tracked child_obl: DropObligation<usize>;
                    }
                    // SAFETY: The caller ensures that the node is locked and the new guard is unique.
                    let child_node = unsafe {
                        let tracked child_owner = subtree.tracked_borrow_child(
                            i as int,
                        ).tracked_borrow_value().tracked_borrow_node();
                        #[verus_spec(with Tracked(guards))]
                        pt.make_guard_unchecked(guard)
                    };
                    let ghost guards1 = *guards;
                    proof {
                        child_obl = child_node.tracked_redeem(guards);
                        assert forall|x: usize| #[trigger]
                            guards.guards.contains(x) == guards_i.guards.contains(x) by {
                            if guards_i.lock_held(x) {
                                assert(guards1.lock_held(x));
                            } else {
                                assert(guards_i.unlocked(x));
                            }
                        }
                        assert(guards.guards =~= guards_i.guards);
                        assert(guards.held == guards_i.held);
                        // No node below the child has a guard.
                        assert forall|j: int|
                            0 <= j < NR_ENTRIES && #[trigger] child0.has_child(
                                j,
                            ) implies child0.child(j).subtree_satisfies(
                            path_i.push_tail(j),
                            node_no_guard::<C>(*guards),
                        ) by {
                            child0.lemma_subtree_satisfies_unroll_once(
                                path_i,
                                node_no_guard::<C>(guards0),
                                j,
                            );
                            assert(node_no_guard::<C>(*guards) == node_no_guard::<C>(guards0));
                        }
                        // Below the top level, no entry is borrowed.
                        assert forall|j: int|
                            0 <= j < NR_ENTRIES && child0.has_child(j) implies !(
                            #[trigger] child0.child(j)).value().is_borrowed() by {
                            PageTableOwner(child0).pt_inv_unroll_present(j);
                        }
                    }
                    let child_node_va = cur_node_va + i * page_size::<C>(cur_level);
                    let child_node_va_end = child_node_va + page_size::<C>(cur_level);
                    let va_start = va_range.start.max(child_node_va);
                    let va_end = va_range.end.min(child_node_va_end);
                    proof {
                        assert(va_start == (if va_range.start < child_node_va {
                            child_node_va
                        } else {
                            va_range.start
                        }));
                        assert(va_end == (if va_range.end < child_node_va_end {
                            va_range.end
                        } else {
                            child_node_va_end
                        }));
                    }
                    // SAFETY: The caller ensures that all the nodes in the sub-tree are locked and all
                    // guards are forgotten.
                    unsafe {
                        let tracked c = subtree.tracked_borrow_child(i as int);
                        #[verus_spec(with Tracked(c), Tracked(cells), Tracked(guards), Tracked(regions), Tracked(child_obl))]
                        dfs_release_lock(guard, child_node, child_node_va, va_start..va_end)
                    };
                    proof {
                        PageTableOwner::<
                            C,
                        >::lemma_metaregion_sound_preserved_slot_owners_eq_subtree(
                            *subtree,
                            root.path,
                            regions1,
                            *regions,
                        );
                        // Every cell removed is below the child, and so below the root.
                        assert forall|a: usize| #[trigger]
                            cells0.contains_key(a) && !cells.contains_key(a) implies addr_under::<
                            C,
                        >(regions0, a, root.path) by {
                            if cells_i.contains_key(a) {
                                assert(addr_under::<C>(regions1, a, path_i));
                                assert forall|p: TreePath<NR_ENTRIES>| #[trigger]
                                    regions0.slot_owners[frame_to_index(
                                        meta_to_frame(a),
                                    )].paths_in_pt.contains(p) implies PageTableOwner::<
                                    C,
                                >::is_prefix_of(root.path, p) by {
                                    assert(PageTableOwner::<C>::is_prefix_of(path_i, p));
                                    root.path.lemma_push_tail_len(i as int);
                                    assert forall|k: int|
                                        0 <= k < root.path.len() implies root.path[k] == p[k] by {
                                        root.path.lemma_push_tail_index(i as int);
                                        assert(path_i[k] == root.path[k]);
                                    }
                                }
                            }
                        }
                        // The root keeps its cell: its slot records a path not below the child.
                        root.path.lemma_push_tail_len(i as int);
                        assert(root.metaregion_sound(regions0));
                        let ridx = frame_to_index(root.meta_slot_paddr()->0);
                        assert(regions0.slot_owners[ridx].paths_in_pt.contains(root.path));
                        assert(!addr_under::<C>(regions0, root_addr, path_i));
                        assert(cells.contains_key(root_addr));
                        // The children not visited yet keep their cells.
                        assert forall|j: int|
                            #![trigger subtree.child(j)]
                            s0 <= j < i && subtree.child(j).value().is_node() implies {
                            let cva = cur_node_va + j * ps;
                            &&& node_cell_held(subtree.child(j).value().node(), *cells)
                            &&& dfs_held_below(
                                subtree.child(j),
                                *cells,
                                cva,
                                if va_range.start < cva {
                                    cva
                                } else {
                                    va_range.start as int
                                },
                                if va_range.end < cva + ps {
                                    va_range.end as int
                                } else {
                                    cva + ps
                                },
                                (depth - 1) as nat,
                            )
                        } by {
                            let cva = cur_node_va + j * ps;
                            PageTableOwner(*subtree).pt_inv_unroll_present(j);
                            subtree.lemma_subtree_satisfies_unroll_once(root.path, f_sound0, j);
                            subtree.lemma_subtree_satisfies_unroll_once(root.path, f_path, j);
                            root.path.lemma_push_tail_preserves_inv(j);
                            root.path.lemma_push_tail_len(j);
                            let pj = root.path.push_tail(j);
                            assert(!PageTableOwner::<C>::is_prefix_of(path_i, pj)) by {
                                root.path.lemma_push_tail_index(i as int);
                                root.path.lemma_push_tail_index(j);
                                assert(path_i[root.path.len() as int]
                                    != pj[root.path.len() as int]);
                            }
                            let cj = subtree.child(j);
                            assert(cj.value().metaregion_sound(regions0));
                            let jidx = frame_to_index(cj.value().meta_slot_paddr()->0);
                            assert(regions0.slot_owners[jidx].paths_in_pt.contains(
                                cj.value().path,
                            ));
                            assert(!addr_under::<C>(
                                regions0,
                                cj.value().node().slot_vaddr(),
                                path_i,
                            ));
                            lemma_dfs_held_below_agree(
                                cj,
                                pj,
                                cells_i,
                                *cells,
                                regions0,
                                path_i,
                                cva,
                                if va_range.start < cva {
                                    cva
                                } else {
                                    va_range.start as int
                                },
                                if va_range.end < cva + ps {
                                    va_range.end as int
                                } else {
                                    cva + ps
                                },
                                (depth - 1) as nat,
                            );
                        }
                        // The children visited before stay unlocked.
                        assert forall|j: int|
                            #![trigger subtree.child(j)]
                            i <= j < e0 && subtree.child(j).value().is_node() implies {
                            let cva = cur_node_va + j * ps;
                            &&& !cells.contains_key(subtree.child(j).value().node().slot_vaddr())
                            &&& dfs_unlocked_below(
                                subtree.child(j),
                                *cells,
                                cva,
                                if va_range.start < cva {
                                    cva
                                } else {
                                    va_range.start as int
                                },
                                if va_range.end < cva + ps {
                                    va_range.end as int
                                } else {
                                    cva + ps
                                },
                                (depth - 1) as nat,
                            )
                        } by {
                            let cva = cur_node_va + j * ps;
                            if j != i {
                                lemma_dfs_unlocked_below_shrink(
                                    subtree.child(j),
                                    cells_i,
                                    *cells,
                                    cva,
                                    if va_range.start < cva {
                                        cva
                                    } else {
                                        va_range.start as int
                                    },
                                    if va_range.end < cva + ps {
                                        va_range.end as int
                                    } else {
                                        cva + ps
                                    },
                                    (depth - 1) as nat,
                                );
                            }
                        }
                    }
                },
                ChildRef::None | ChildRef::Frame(_, _, _) => {
                    proof {
                        assert(!child0.value().is_node());
                    }
                },
            }
        }
    }
    // Upstream, `cur_node` is dropped here, which unlocks it.

    let ghost cells1 = *cells;
    proof_decl! {
        let tracked root_cell = cells.tracked_remove(root_addr);
    }
    {
        let tracked node_owner = subtree.tracked_borrow_value().tracked_borrow_node();
        proof {
            node_owner.tracked_lemma_holds(&root_cell);
        }
        #[verus_spec(with Tracked(node_owner), Tracked(root_cell), Tracked(guards), Tracked(obl), Tracked(regions.tracked_borrow_slot_owner(cur_node.inner.start_paddr_spec()).metadata_perm.tracked_borrow()))]
        cur_node.unlock();
    }
    proof {
        assert(cells.dom() =~= guards.held.dom());
        if cur_level > 1 {
            let ps = page_size::<C>(cur_level) as int;
            assert forall|j: int|
                #![trigger subtree.child(j)]
                0 <= j < NR_ENTRIES && (va_range.start - cur_node_va) / ps <= j < ceil_div(
                    va_range.end - cur_node_va,
                    ps,
                ) && subtree.child(j).value().is_node() implies {
                let cva = cur_node_va + j * ps;
                &&& !cells.contains_key(subtree.child(j).value().node().slot_vaddr())
                &&& dfs_unlocked_below(
                    subtree.child(j),
                    *cells,
                    cva,
                    if va_range.start < cva {
                        cva
                    } else {
                        va_range.start as int
                    },
                    if va_range.end < cva + ps {
                        va_range.end as int
                    } else {
                        cva + ps
                    },
                    (depth - 1) as nat,
                )
            } by {
                let cva = cur_node_va + j * ps;
                lemma_dfs_unlocked_below_shrink(
                    subtree.child(j),
                    cells1,
                    *cells,
                    cva,
                    if va_range.start < cva {
                        cva
                    } else {
                        va_range.start as int
                    },
                    if va_range.end < cva + ps {
                        va_range.end as int
                    } else {
                        cva + ps
                    },
                    (depth - 1) as nat,
                );
            }
        }
    }
}

/// `pt` is a well-formed page-table subtree located at `path`.
pub open spec fn pt_at<C: PageTableConfig>(pt: PageTableOwner<C>, path: TreePath<NR_ENTRIES>) -> bool {
    &&& pt.pt_inv()
    &&& pt.pt_complete()
    &&& path.inv()
    &&& path.len() <= C::NR_LEVELS
    &&& path.len() == pt.0.level()
    &&& pt.0.value().parent_level == (C::NR_LEVELS + 1 - pt.0.level()) as PagingLevel
}

/// The mappings below the `j`-th child of `t`, where `t` is located at `path`.
spec fn child_mappings<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    path: TreePath<NR_ENTRIES>,
    j: int,
) -> Set<Mapping> {
    PageTableOwner(t.child(j)).view_rec(path.push_tail(j))
}

/// The union of the mappings below the first `n` children of `t`.
spec fn children_mappings_upto<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    path: TreePath<NR_ENTRIES>,
    n: int,
) -> Set<Mapping>
    decreases n,
{
    if n <= 0 {
        Set::empty()
    } else {
        children_mappings_upto(t, path, n - 1).union(child_mappings(t, path, n - 1))
    }
}

/// The sum of the mapping counts below the first `n` children of `t`.
spec fn children_mappings_len_upto<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    path: TreePath<NR_ENTRIES>,
    n: int,
) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        children_mappings_len_upto(t, path, n - 1) + child_mappings(t, path, n - 1).len()
    }
}

/// Facts about the `j`-th child of a node located at `path`.
proof fn lemma_pt_at_child<C: PageTableConfig>(
    pt: PageTableOwner<C>,
    path: TreePath<NR_ENTRIES>,
    j: int,
)
    requires
        pt_at(pt, path),
        pt.0.value().is_node(),
        0 <= j < NR_ENTRIES,
    ensures
        path.len() < C::NR_LEVELS,
        pt.0.has_child(j),
        PageTableOwner::<C>::pt_edge_at(pt.0, j),
        pt.0.child(j).inv(),
        pt.0.child(j).value().inv(),
        pt.0.child(j).level() == pt.0.level() + 1,
        pt.0.child(j).value().parent_level == pt.0.value().node().level(),
        pt_at(PageTableOwner(pt.0.child(j)), path.push_tail(j)),
{
    C::lemma_paging_consts_properties();
    pt.pt_inv_unroll(j);
    assert(pt.0.value().inv());
    assert(pt.0.value().parent_level == pt.0.value().node().level() + 1);
    assert(pt.0.value().node().level() >= 1);
    assert(path.len() < C::NR_LEVELS);
    assert(pt.0.children()[j] is Some);
    assert(pt.0.child(j).inv());
    path.lemma_push_tail_len(j);
    path.lemma_push_tail_preserves_inv(j);
    assert(pt.0.child(j).value().parent_level == (C::NR_LEVELS + 1 - pt.0.child(j).level()) as PagingLevel);
}


/// The union of the first `n` children's mappings is a disjoint union.
proof fn lemma_children_mappings_upto<C: PageTableConfig>(
    pt: PageTableOwner<C>,
    path: TreePath<NR_ENTRIES>,
    n: int,
)
    requires
        pt_at(pt, path),
        pt.0.value().is_node(),
        0 <= n <= NR_ENTRIES,
    ensures
        children_mappings_upto(pt.0, path, n).len() == children_mappings_len_upto(pt.0, path, n),
        forall|m: Mapping|
            #[trigger] children_mappings_upto(pt.0, path, n).contains(m) <==> exists|j: int|
                0 <= j < n && #[trigger] child_mappings(pt.0, path, j).contains(m),
    decreases n,
{
    if n > 0 {
        lemma_children_mappings_upto(pt, path, n - 1);
        let a = children_mappings_upto(pt.0, path, n - 1);
        let b = child_mappings(pt.0, path, n - 1);
        assert(a.disjoint(b)) by {
            assert forall|m: Mapping| a.contains(m) implies !b.contains(m) by {
                if b.contains(m) {
                    let j = choose|j: int|
                        0 <= j < n - 1 && #[trigger] child_mappings(pt.0, path, j).contains(m);
                    lemma_pt_at_child(pt, path, j);
                    lemma_pt_at_child(pt, path, n - 1);
                    PageTableOwner(pt.0.child(j)).lemma_view_rec_vaddr_range(
                        path.push_tail(j),
                        m,
                    );
                    PageTableOwner(pt.0.child(n - 1)).lemma_view_rec_vaddr_range(
                        path.push_tail(n - 1),
                        m,
                    );
                    let size = crate::mm::page_size::<C>(
                        (C::NR_LEVELS - path.len()) as PagingLevel,
                    );
                    sibling_paths_disjoint::<C>(path, j, n - 1, size);
                    lemma_vaddr_of_eq_int::<C>(path.push_tail(j));
                    lemma_vaddr_of_eq_int::<C>(path.push_tail(n - 1));
                }
            };
        };
        vstd::set_lib::lemma_set_disjoint_lens(a, b);
        assert forall|m: Mapping|
            #[trigger] children_mappings_upto(pt.0, path, n).contains(m) <==> exists|j: int|
                0 <= j < n && #[trigger] child_mappings(pt.0, path, j).contains(m) by {
            if exists|j: int| 0 <= j < n && #[trigger] child_mappings(pt.0, path, j).contains(m) {
                let j = choose|j: int|
                    0 <= j < n && #[trigger] child_mappings(pt.0, path, j).contains(m);
                if j < n - 1 {
                    assert(a.contains(m));
                }
            }
        };
    } else {
        assert forall|m: Mapping|
            #[trigger] children_mappings_upto(pt.0, path, n).contains(m) <==> exists|j: int|
                0 <= j < n && #[trigger] child_mappings(pt.0, path, j).contains(m) by {};
    }
}

/// A subtree's mappings form a finite set. For a node, it is the disjoint union of
/// its children's mappings.
proof fn lemma_view_rec_len<C: PageTableConfig>(pt: PageTableOwner<C>, path: TreePath<NR_ENTRIES>)
    requires
        pt_at(pt, path),
    ensures
        pt.0.value().is_node() && path.len() < C::NR_LEVELS ==> pt.view_rec(path).len()
            == children_mappings_len_upto(pt.0, path, NR_ENTRIES as int),
    decreases INC_LEVELS - path.len(),
{
    if pt.0.value().is_node() && path.len() < C::NR_LEVELS {
        lemma_children_mappings_upto(pt, path, NR_ENTRIES as int);
        let u = children_mappings_upto(pt.0, path, NR_ENTRIES as int);
        assert(pt.view_rec(path) =~= u) by {
            assert forall|m: Mapping| pt.view_rec(path).contains(m) implies u.contains(m) by {
                let i = pt.view_rec_contains_choose(path, m);
                assert(child_mappings(pt.0, path, i).contains(m));
            };
            assert forall|m: Mapping| u.contains(m) implies pt.view_rec(path).contains(m) by {
                let j = choose|j: int|
                    0 <= j < NR_ENTRIES && #[trigger] child_mappings(pt.0, path, j).contains(m);
                lemma_pt_at_child(pt, path, j);
                pt.lemma_view_rec_contains_intro(path, m, j);
            };
        };
    }
}

/// The sum of the children's mapping counts never exceeds the total.
proof fn lemma_children_mappings_len_upto_mono<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    path: TreePath<NR_ENTRIES>,
    n: int,
    total: int,
)
    requires
        0 <= n <= total,
    ensures
        children_mappings_len_upto(t, path, n) <= children_mappings_len_upto(t, path, total),
    decreases total - n,
{
    if n < total {
        lemma_children_mappings_len_upto_mono(t, path, n, total - 1);
    }
}

/// The number of mappings in a well-formed subtree fits in a `usize`.
/// Kept as a separate lemma, rather than inlined into its single call site,
/// to isolate the set-cardinality proof from `dfs_mark_stray_and_unlock`'s
/// own query, which is already large enough to need `spinoff_prover`.
proof fn lemma_view_rec_len_bound<C: PageTableConfig>(
    pt: PageTableOwner<C>,
    path: TreePath<NR_ENTRIES>,
)
    requires
        pt_at(pt, path),
    ensures
        pt.view_rec(path).len() < usize::MAX,
{
    let s = pt.view_rec(path);
    pt.lemma_view_rec_mapping_inv(path);
    assert forall|m1: Mapping, m2: Mapping|
        #![trigger s.contains(m1), s.contains(m2)]
        s.contains(m1) && s.contains(m2) && m1 != m2 implies Mapping::disjoint_vaddrs(m1, m2) by {
        pt.lemma_view_rec_disjoint_vaddrs(path, m1, m2);
    };
    vstd::arithmetic::power2::lemma2_to64();
    assert forall|m: Mapping| #[trigger] s.contains(m) implies 0 <= m.va_range.start
        && m.va_range.end <= vstd::arithmetic::power2::pow2(64) by {
        assert(m.inv());
    };
    crate::specs::mm::page_table::mapping_set_lemmas::lemma_mapping_set_cardinality_in_range(
        s,
        0,
        vstd::arithmetic::power2::pow2(64) as int,
    );
}

/// At a level-1 node every present PTE is a 4K frame, so the number of mappings
/// equals the number of present PTEs.
proof fn lemma_leaf_node_len<C: PageTableConfig>(
    pt: PageTableOwner<C>,
    path: TreePath<NR_ENTRIES>,
    n: int,
)
    requires
        pt_at(pt, path),
        pt.0.value().is_node(),
        pt.0.value().node().level() == 1,
        1 < C::NR_LEVELS,
        0 <= n <= NR_ENTRIES,
    ensures
        children_mappings_len_upto(pt.0, path, n) == crate::specs::mm::page_table::node::count_present_upto(
            pt.0.value().node().ptes(),
            n,
        ),
    decreases n,
{
    if n > 0 {
        lemma_leaf_node_len(pt, path, n - 1);
        let j = n - 1;
        let cp = pt.0.value().node().ptes();
        lemma_pt_at_child(pt, path, j);
        let child = pt.0.child(j);
        let c = child.value();
        // A level-1 node has no node children: its child would be at level 0.
        assert(!c.is_node());
        assert(c.match_pte(cp[j], 1));
        if c.is_frame() {
            assert(child_mappings(pt.0, path, j).len() == 1);
        } else {
            assert(child_mappings(pt.0, path, j) =~= Set::<Mapping>::empty());
        }
    }
}

/// The entry, if it is a page-table node, has its lock cell in `cells`, ready to
/// be unlocked.
pub open spec fn node_held<C: PageTableConfig>(cells: Map<usize, PtLockCell>) -> spec_fn(
    EntryOwner<C>,
    TreePath<NR_ENTRIES>,
) -> bool {
    |e: EntryOwner<C>, p: TreePath<NR_ENTRIES>| e.is_node() ==> node_cell_held(e.node(), cells)
}

/// The entry, if it is a page-table node, has no lock cell in `cells`.
pub open spec fn node_released<C: PageTableConfig>(cells: Map<usize, PtLockCell>) -> spec_fn(
    EntryOwner<C>,
    TreePath<NR_ENTRIES>,
) -> bool {
    |e: EntryOwner<C>, p: TreePath<NR_ENTRIES>|
        e.is_node() ==> !cells.contains_key(e.node().slot_vaddr())
}

/// The entry, if it is a page-table node, is unlocked as far as this thread
/// knows: it has no live guard and its lock cell is not held.
pub open spec fn node_unlocked_by<C: PageTableConfig>(guards: Guards) -> spec_fn(
    EntryOwner<C>,
    TreePath<NR_ENTRIES>,
) -> bool {
    |e: EntryOwner<C>, p: TreePath<NR_ENTRIES>|
        e.is_node() ==> {
            &&& guards.unlocked(e.node().slot_vaddr())
            &&& !guards.held.contains_key(e.node().slot_vaddr())
        }
}

/// A sub-tree whose cells are all released, and none of whose nodes has a
/// guard (in `guards0`, with the same guards as `guards`), is unlocked.
proof fn lemma_subtree_unlocked<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    guards0: Guards,
    guards: Guards,
    cells: Map<usize, PtLockCell>,
)
    requires
        t.inv(),
        t.subtree_satisfies(t.value().path, node_released::<C>(cells)),
        guards.cells_wf(cells),
        children_no_guard(t, guards0),
        guards.guards == guards0.guards,
        t.value().is_node() ==> guards.unlocked(t.value().node().slot_vaddr()),
    ensures
        t.subtree_satisfies(t.value().path, node_unlocked_by::<C>(guards)),
{
    let path = t.value().path;
    let f_rel = node_released::<C>(cells);
    let f_ng = node_no_guard::<C>(guards0);
    let f_unl = node_unlocked_by::<C>(guards);
    assert forall|e: EntryOwner<C>, q: TreePath<NR_ENTRIES>|
        e.inv() && #[trigger] f_rel(e, q) && f_ng(e, q) implies f_unl(e, q) by {}
    assert forall|j: int|
        0 <= j < t.children().len() && #[trigger] t.has_child(j) implies t.child(j).subtree_satisfies(
        path.push_tail(j),
        f_unl,
    ) by {
        t.lemma_subtree_satisfies_unroll_once(path, f_rel, j);
        t.child(j).lemma_subtree_satisfies_implies_and(path.push_tail(j), f_rel, f_ng, f_unl);
    }
}

/// The sub-tree is sound with respect to `regions`, as far as a sub-tree just
/// detached from its parent can be: its root's node is, its root's slot records
/// exactly the root's path, and every child sub-tree is. Unlike
/// [`PageTableOwner::metaregion_sound`], `replace_child` preserves this for the
/// entry it detaches.
pub open spec fn detached_sound<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    regions: MetaRegionOwners,
) -> bool {
    &&& t.value().node().metaregion_sound_node(regions)
    &&& regions.slot_owners[frame_to_index(t.value().meta_slot_paddr()->0)].paths_in_pt
        == set![t.value().path]
    &&& forall|j: int|
        #![trigger t.has_child(j)]
        0 <= j < NR_ENTRIES && t.has_child(j) ==> t.child(j).subtree_satisfies(
            t.value().path.push_tail(j),
            PageTableOwner::<C>::metaregion_sound_pred(regions),
        )
}

/// The entry's VA range overlaps `barrier`. An entry's range is the part of the
/// address space its parent maps through it, as in `CursorOwner::overlaps_barrier`.
pub open spec fn entry_overlaps<'r, C: PageTableConfig>(barrier: Range<Vaddr>) -> spec_fn(
    EntryOwner<C>,
    TreePath<NR_ENTRIES>,
) -> bool {
    |e: EntryOwner<C>, q: TreePath<NR_ENTRIES>|
        CursorOwner::<'r, C>::overlaps_barrier(e, q, barrier)
}

/// If a sub-tree's range lies inside `barrier`, every entry of it overlaps
/// `barrier`: a child's range lies inside its parent's.
pub proof fn lemma_subtree_within_barrier<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    path: TreePath<NR_ENTRIES>,
    barrier: Range<Vaddr>,
)
    requires
        pt_at(PageTableOwner(t), path),
        barrier.start <= vaddr_of::<C>(path),
        vaddr_of::<C>(path) as int + page_size::<C>(t.value().parent_level) <= barrier.end,
    ensures
        t.subtree_satisfies(path, entry_overlaps::<C>(barrier)),
    decreases INC_LEVELS - t.level(),
{
    use crate::specs::mm::page_table::cursor::page_size_lemmas::*;
    C::lemma_paging_consts_properties();
    let pl = t.value().parent_level;
    // The entry's range is not empty.
    if pl >= 2 {
        lemma_page_size_next::<C>((pl - 1) as PagingLevel);
    } else {
        lemma_page_size_next::<C>(1);
    }
    if t.value().is_node() {
        assert forall|i: int|
            0 <= i < t.children().len() && #[trigger] t.has_child(i) implies t.child(
            i,
        ).subtree_satisfies(path.push_tail(i), entry_overlaps::<C>(barrier)) by {
            lemma_pt_at_child(PageTableOwner(t), path, i);
            let lv = (C::NR_LEVELS - path.len()) as PagingLevel;
            let ps = page_size::<C>(lv) as int;
            PageTableOwner::<C>::lemma_vaddr_push_tail_eq(path, i);
            lemma_vaddr_of_eq_int::<C>(path);
            lemma_vaddr_of_eq_int::<C>(path.push_tail(i));
            lemma_page_size_next::<C>(lv);
            crate::arch::mm::lemma_nr_subpage_per_huge_eq_nr_entries();
            assert(t.child(i).value().parent_level == lv);
            assert(page_size::<C>(pl) as int == ps * NR_ENTRIES);
            assert(i * ps + ps == (i + 1) * ps) by {
                vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(ps, i, 1);
            }
            assert((i + 1) * ps <= NR_ENTRIES * ps) by {
                vstd::arithmetic::mul::lemma_mul_inequality(i + 1, NR_ENTRIES as int, ps);
            }
            assert(ps * NR_ENTRIES == NR_ENTRIES * ps) by {
                vstd::arithmetic::mul::lemma_mul_is_commutative(ps, NR_ENTRIES as int);
            }
            lemma_subtree_within_barrier(t.child(i), path.push_tail(i), barrier);
        }
    } else if t.level() < INC_LEVELS - 1 {
        assert forall|i: int| 0 <= i < t.children().len() implies !#[trigger] t.has_child(i) by {
            PageTableOwner(t).pt_inv_non_node(i);
        }
    }
}

/// A subtree that holds its cells keeps them when only cells below `prefix`
/// change, if the subtree is not below `prefix`.
proof fn lemma_subtree_held_agree<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    path: TreePath<NR_ENTRIES>,
    c0: Map<usize, PtLockCell>,
    c1: Map<usize, PtLockCell>,
    regions: MetaRegionOwners,
    prefix: TreePath<NR_ENTRIES>,
)
    requires
        PageTableOwner(t).pt_inv(),
        path.inv(),
        path.len() == t.level(),
        t.subtree_satisfies(path, node_held::<C>(c0)),
        t.subtree_satisfies(path, PageTableOwner::<C>::metaregion_sound_pred(regions)),
        t.subtree_satisfies(path, PageTableOwner::<C>::path_correct_pred()),
        forall|a: usize| #[trigger]
            c0.contains_key(a) && !addr_under::<C>(regions, a, prefix) ==> c1.contains_key(a)
                && c1[a] == c0[a],
        prefix.len() <= path.len(),
        !PageTableOwner::<C>::is_prefix_of(prefix, path),
    ensures
        t.subtree_satisfies(path, node_held::<C>(c1)),
    decreases INC_LEVELS - t.level(),
{
    let f_held0 = node_held::<C>(c0);
    let f_sound = PageTableOwner::<C>::metaregion_sound_pred(regions);
    let f_path = PageTableOwner::<C>::path_correct_pred();
    let e = t.value();
    if e.is_node() {
        // The node's slot records only its own path, which is not below `prefix`.
        let idx = frame_to_index(e.meta_slot_paddr()->0);
        assert(regions.slot_owners[idx].paths_in_pt.contains(e.path));
        assert(!addr_under::<C>(regions, e.node().slot_vaddr(), prefix));
    }
    if t.level() < INC_LEVELS - 1 {
        assert forall|i: int|
            0 <= i < t.children().len() && #[trigger] t.has_child(i) implies t.child(
            i,
        ).subtree_satisfies(path.push_tail(i), node_held::<C>(c1)) by {
            if e.is_node() {
                PageTableOwner(t).pt_inv_unroll_present(i);
            } else {
                PageTableOwner(t).pt_inv_non_node(i);
            }
            t.lemma_subtree_satisfies_unroll_once(path, f_held0, i);
            t.lemma_subtree_satisfies_unroll_once(path, f_sound, i);
            t.lemma_subtree_satisfies_unroll_once(path, f_path, i);
            path.lemma_push_tail_preserves_inv(i);
            lemma_not_prefix_push_tail::<C>(prefix, path, i);
            lemma_subtree_held_agree(t.child(i), path.push_tail(i), c0, c1, regions, prefix);
        }
    }
}

/// A released subtree stays released when cells are removed.
proof fn lemma_subtree_released_shrink<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    path: TreePath<NR_ENTRIES>,
    c0: Map<usize, PtLockCell>,
    c1: Map<usize, PtLockCell>,
)
    requires
        t.inv(),
        t.subtree_satisfies(path, node_released::<C>(c0)),
        forall|a: usize| #[trigger] c1.contains_key(a) ==> c0.contains_key(a),
    ensures
        t.subtree_satisfies(path, node_released::<C>(c1)),
{
    assert forall|e: EntryOwner<C>, p: TreePath<NR_ENTRIES>|
        e.inv() && #[trigger] node_released::<C>(c0)(e, p) implies node_released::<C>(c1)(e, p) by {}
    t.lemma_subtree_satisfies_implies(path, node_released::<C>(c0), node_released::<C>(c1));
}

/// A subtree whose root is not a page-table node has no page-table nodes.
proof fn lemma_non_node_released<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    path: TreePath<NR_ENTRIES>,
    cells: Map<usize, PtLockCell>,
)
    requires
        PageTableOwner(t).pt_inv(),
        !t.value().is_node(),
    ensures
        t.subtree_satisfies(path, node_released::<C>(cells)),
{
    if t.level() < INC_LEVELS - 1 {
        assert forall|i: int| 0 <= i < t.children().len() implies !#[trigger] t.has_child(i) by {
            PageTableOwner(t).pt_inv_non_node(i);
        }
    }
}


/// Marks all the nodes in the sub-tree rooted at the node as stray, and
/// returns the num of pages mapped within the sub-tree.
///
/// It must be called upon the node after the node is removed from the parent
/// page table. It also unlocks the nodes in the sub-tree.
///
/// This function returns the number of physical frames mapped in the sub-tree.
///
/// # Safety
///
/// The caller must ensure that all the nodes in the sub-tree are locked
/// and all guards are forgotten.
///
/// This function must not be called upon a shared node, e.g., the second-
/// top level nodes that the kernel space and user space share.
#[verus_spec(res =>
    with Tracked(subtree): Tracked<&mut OwnerSubtree<C>>,
        Tracked(cells): Tracked<&mut Map<usize, PtLockCell>>,
        Tracked(guards): Tracked<&mut Guards>,
        Tracked(regions): Tracked<&mut MetaRegionOwners>,
        Tracked(obl): Tracked<DropObligation<usize>>
    requires
        // `old(subtree)` is the owner of the sub-tree rooted at `sub_tree`'s node.
        PageTableOwner(*old(subtree)).inv(),
        detached_sound(*old(subtree), *old(regions)),
        old(subtree).value().node().relate_guard(sub_tree),
        // Not a top-level node, whose children may be shared with another page table.
        old(subtree).value().node().level() < C::NR_LEVELS,
        // Every node in the sub-tree is locked by this thread...
        old(subtree).subtree_satisfies(old(subtree).value().path, node_held::<C>(*old(cells))),
        old(guards).cells_wf(*old(cells)),
        // ...and every guard but the root's is forgotten. The root's guard has
        // been redeemed from the `Guards` ledger: `obl` is its drop obligation.
        children_no_guard(*old(subtree), *old(guards)),
        old(guards).unlocked(old(subtree).value().node().slot_vaddr()),
        obl.value() == old(subtree).value().node().slot_vaddr(),
        old(regions).inv(),
    ensures
        // The number of frames equals the number of mappings in the old(subtree).
        res as nat == PageTableOwner(*old(subtree))@.mappings.len(),
        // Every node in the sub-tree is unlocked: its cell went back to its lock.
        old(subtree).subtree_satisfies(old(subtree).value().path, node_released::<C>(*final(cells))),
        // ...so this thread neither has a guard on nor holds the cell of any of them.
        old(subtree).subtree_satisfies(old(subtree).value().path, node_unlocked_by::<C>(*final(guards))),
        // Only cells of nodes in the sub-tree are removed.
        forall|a: usize|
            #[trigger] final(cells).contains_key(a) ==> old(cells).contains_key(a)
                && final(cells)[a] == old(cells)[a],
        forall|a: usize|
            #[trigger] old(cells).contains_key(a) && !final(cells).contains_key(a) ==> addr_under::<C>(
                *old(regions),
                a,
                old(subtree).value().path,
            ),
        final(guards).cells_wf(*final(cells)),
        final(guards).guards == old(guards).guards,
        final(regions).inv(),
        final(regions).slot_owners == old(regions).slot_owners,
        final(regions).slots == old(regions).slots,
        final(regions).parentage == old(regions).parentage,
        // The conversion to `&mut` is behaviour-preserving for now; the
        // stray views are what will change here.
        *final(subtree) == *old(subtree),
    decreases INC_LEVELS - old(subtree).level(),
)]
#[verifier::spinoff_prover]
#[verifier::loop_isolation(false)]
pub unsafe fn dfs_mark_stray_and_unlock<'rcu, C: PageTableConfig>(
    rcu_guard: &'rcu dyn InAtomicMode,
    mut sub_tree: PageTableGuard<'rcu, C>,
) -> usize {
    let ghost root = subtree.value();
    let ghost root_addr = root.node().slot_vaddr();
    let ghost path = root.path;
    let ghost regions0 = *regions;
    let ghost cells0 = *cells;
    let ghost guards0 = *guards;
    let ghost f_sound0 = PageTableOwner::<C>::metaregion_sound_pred(regions0);
    let ghost f_path = PageTableOwner::<C>::path_correct_pred();
    proof {
        C::lemma_paging_consts_properties();
        PageTableOwner::<C>::lemma_pt_inv_implies_path_correct(*subtree, path);
        assert(pt_at(PageTableOwner(*subtree), path));
        lemma_pt_at_child(PageTableOwner(*subtree), path, 0);
        lemma_view_rec_len(PageTableOwner(*subtree), path);
        lemma_view_rec_len_bound(PageTableOwner(*subtree), path);
        assert(node_cell_held(root.node(), cells0));
        // The root's slot records the root's path, so the root is below it.
        let idx = frame_to_index(root.meta_slot_paddr()->0);
        assert(regions0.slot_owners[idx].paths_in_pt == set![root.path]);
        assert(addr_under::<C>(regions0, root_addr, path));
    }

    // Mark the node as stray. The lock is held, so we have exclusive access.
    proof_decl! {
        let tracked mut root_cell = cells.tracked_remove(root_addr);
    }
    proof {
        let tracked node_owner = subtree.tracked_borrow_value().tracked_borrow_node();
        node_owner.tracked_lemma_holds(&root_cell);
    }
    let stray = {
        #[verus_spec(with
            Tracked(regions.tracked_borrow_slot_owner(sub_tree.inner.start_paddr_spec()).metadata_perm.tracked_borrow()),
            Ghost(root_cell.value().meta.stray.id())
        )]
        sub_tree.stray_mut()
    };
    let _was_stray = stray.replace(
        Tracked(root_cell.tracked_borrow_mut_stray_cell()),
        true,
    );
    proof {
        // Keep the payload's model in step with the cell just written, or
        // the bundle no longer satisfies `inv` and cannot be unlocked.
        root_cell.tracked_set_stray(true);
    }
    let ghost marked_cell = root_cell;
    proof {
        let tracked node_owner = subtree.tracked_borrow_value().tracked_borrow_node();
        assert(node_owner.holds(root_cell));
        assert(node_owner.count_consistent(root_cell));
        node_owner.lemma_holds_inv_bundle(root_cell);
        cells.tracked_insert(root_addr, root_cell);
    }

    let level = {
        #[verus_spec(with Tracked(Some(regions.tracked_borrow_slot_owner(sub_tree.inner.start_paddr_spec()).metadata_perm.tracked_borrow())))]
        sub_tree.level()
    };

    if level == 1 {
        let nr_children = {
            let tracked node_owner = subtree.tracked_borrow_value().tracked_borrow_node();
            let tracked cell = cells.tracked_borrow(root_addr);
            #[verus_spec(with Tracked(node_owner), Tracked(cell),
                Tracked(regions.tracked_borrow_slot_owner(sub_tree.inner.start_paddr_spec()).metadata_perm.tracked_borrow()))]
            sub_tree.nr_children()
        };
        proof {
            lemma_leaf_node_len(PageTableOwner(*subtree), path, NR_ENTRIES as int);
            // A level-1 node has no page-table node children.
            assert forall|j: int|
                0 <= j < NR_ENTRIES && #[trigger] subtree.has_child(j) implies subtree.child(
                j,
            ).subtree_satisfies(path.push_tail(j), node_released::<C>(cells0.remove(root_addr))) by {
                lemma_pt_at_child(PageTableOwner(*subtree), path, j);
                lemma_non_node_released(
                    subtree.child(j),
                    path.push_tail(j),
                    cells0.remove(root_addr),
                );
            }
        }
        // Dropping the guard unlocks the node.
        proof_decl! {
            let tracked root_cell = cells.tracked_remove(root_addr);
        }
        {
            let tracked node_owner = subtree.tracked_borrow_value().tracked_borrow_node();
            #[verus_spec(with Tracked(node_owner), Tracked(root_cell), Tracked(guards), Tracked(obl),
                Tracked(regions.tracked_borrow_slot_owner(sub_tree.inner.start_paddr_spec()).metadata_perm.tracked_borrow()))]
            sub_tree.unlock();
        }
        proof {
            assert(cells.dom() =~= guards.held.dom());
            assert(*cells =~= cells0.remove(root_addr));
            assert(subtree.subtree_satisfies(path, node_released::<C>(*cells)));
            lemma_subtree_unlocked(*subtree, guards0, *guards, *cells);
        }
        return nr_children as usize;
    }

    proof {
        // Marking the root stray replaced its cell with one of the same identity,
        // so every node that held its cell still does.
        assert(marked_cell.lock_const() == cells0[root_addr].lock_const());
        assert forall|e: EntryOwner<C>, p: TreePath<NR_ENTRIES>|
            e.inv() && #[trigger] node_held::<C>(cells0)(e, p) implies node_held::<C>(*cells)(
            e,
            p,
        ) by {}
        assert forall|j: int| 0 <= j < NR_ENTRIES implies #[trigger] subtree.child(
            j,
        ).subtree_satisfies(path.push_tail(j), f_sound0) by {
            lemma_pt_at_child(PageTableOwner(*subtree), path, j);
        }
        assert forall|j: int| 0 <= j < NR_ENTRIES implies #[trigger] subtree.child(
            j,
        ).subtree_satisfies(path.push_tail(j), node_held::<C>(*cells)) by {
            lemma_pt_at_child(PageTableOwner(*subtree), path, j);
            subtree.lemma_subtree_satisfies_unroll_once(path, node_held::<C>(cells0), j);
            subtree.child(j).lemma_subtree_satisfies_implies(
                path.push_tail(j),
                node_held::<C>(cells0),
                node_held::<C>(*cells),
            );
        }
    }
    /* Origin Rust:
     *     for i in (0..nr_subpage_per_huge::<C>()).rev() {
     *         let child = sub_tree.entry(i);
     *         match child.to_ref() {
     *             PteStateRef::PageTable(pt) => {
     *                 // SAFETY: The caller ensures that the node is locked and the new guard is unique.
     *                 let locked_pt = unsafe { pt.make_guard_unchecked(rcu_guard) };
     *                 // SAFETY: The caller ensures that all the nodes in the sub-tree are locked and all
     *                 // guards are forgotten.
     *                 num_frames += unsafe { dfs_mark_stray_and_unlock(rcu_guard, locked_pt) };
     *             }
     *             PteStateRef::Absent | PteStateRef::Mapped(_) => {}
     *         }
     *     }
     *
     * Three departures from upstream, all deliberate:
     *
     * 1. `for .. .rev()` became a `while` with an explicit `invariant` and
     *    `decreases`, which Verus needs to carry `num_frames ==
     *    children_mappings_len_upto(..)` across iterations. Ascending order is
     *    equivalent: the loop only sums over children.
     *
     * 2. A `Mapped` child contributes 1 here, where upstream contributes 0.
     *    Upstream counts only level-1 `nr_children()`, so a huge-page mapping
     *    at a higher level is not counted at all -- `num_unmapped` in
     *    `vm_space` would report zero frames for unmapping a huge page. That
     *    looks like an upstream bug: its own doc says the result is "the
     *    number of physical frames mapped in the sub-tree". This port counts
     *    one per mapping, which is what the contract `res as nat ==
     *    PageTableOwner(*subtree)@.mappings.len()` states. NOT YET RAISED
     *    UPSTREAM -- until it is, `ostd` differs from Asterinas here in
     *    observable behaviour.
     *
     * 3. `PteStateRef` is upstream's current name for what this tree still
     *    calls `ChildRef`, and `sub_tree.entry(i)` replaces
     *    `PageTableGuard::entry(sub_tree, i)`. Renames only.
     */
    let mut num_frames: usize = 0;
    let end = nr_subpage_per_huge::<C>();
    let mut i: usize = 0;
    // The loop reads the tree and recurses into its children; it never
    // changes it. Pinning that is what lets the `&mut` borrow of a child be
    // handed to the recursive call without losing the parent's identity.
    let ghost subtree0 = *subtree;
    while i < end
        invariant
            *subtree == subtree0,
            0 <= i <= end,
            end == NR_ENTRIES,
            level == root.node().level(),
            1 < level < C::NR_LEVELS,
            root == subtree.value(),
            root_addr == root.node().slot_vaddr(),
            path == root.path,
            pt_at(PageTableOwner(*subtree), path),
            PageTableOwner(*subtree).inv(),
            root.node().metaregion_sound_node(*regions),
            regions0.slot_owners[frame_to_index(root.meta_slot_paddr()->0)].paths_in_pt
                == set![root.path],
            forall|j: int|
                #![trigger subtree.child(j)]
                0 <= j < NR_ENTRIES ==> subtree.child(j).subtree_satisfies(path.push_tail(j), f_sound0),
            subtree.subtree_satisfies(path, f_path),
            f_sound0 == PageTableOwner::<C>::metaregion_sound_pred(regions0),
            f_path == PageTableOwner::<C>::path_correct_pred(),
            children_mappings_len_upto(*subtree, path, NR_ENTRIES as int) < usize::MAX,
            num_frames == children_mappings_len_upto(*subtree, path, i as int),
            root.node().relate_guard(sub_tree),
            guards.guards == guards0.guards,
            guards0 == *old(guards),
            regions0 == *old(regions),
            cells0 == *old(cells),
            regions.inv(),
            regions.slot_owners == regions0.slot_owners,
            regions.slots == regions0.slots,
            regions.parentage == regions0.parentage,
            guards.cells_wf(*cells),
            children_no_guard(*subtree, guards0),
            // The root keeps its (marked) cell.
            cells.contains_key(root_addr),
            cells[root_addr] == marked_cell,
            node_cell_held(root.node(), *cells),
            // Only cells below the root's children visited so far are removed.
            forall|a: usize|
                #[trigger] cells.contains_key(a) && a != root_addr ==> cells0.contains_key(a)
                    && cells[a] == cells0[a],
            forall|a: usize|
                #[trigger] cells0.contains_key(a) && !cells.contains_key(a) ==> addr_under::<C>(
                    regions0,
                    a,
                    path,
                ),
            // Children visited so far are unlocked; the rest are still locked.
            forall|j: int|
                #![trigger subtree.child(j)]
                0 <= j < i ==> subtree.child(j).subtree_satisfies(
                    path.push_tail(j),
                    node_released::<C>(*cells),
                ),
            forall|j: int|
                #![trigger subtree.child(j)]
                i <= j < NR_ENTRIES ==> subtree.child(j).subtree_satisfies(
                    path.push_tail(j),
                    node_held::<C>(*cells),
                ),
        decreases end - i,
    {
        let ghost ii = i as int;
        let ghost regions_i = *regions;
        let ghost cells_i = *cells;
        let ghost path_i = path.push_tail(ii);
        proof {
            lemma_pt_at_child(PageTableOwner(*subtree), path, ii);
            PageTableOwner(*subtree).pt_inv_unroll(ii);
            subtree.lemma_subtree_satisfies_unroll_once(path, f_path, ii);
            path.lemma_push_tail_preserves_inv(ii);
            PageTableOwner::<C>::lemma_metaregion_sound_preserved_slot_owners_eq_subtree(
                subtree.child(ii),
                path_i,
                regions0,
                *regions,
            );
        }
        let ghost child0 = subtree.child(ii);
        let child = {
            let tracked parent_owner = subtree.tracked_borrow_value().tracked_borrow_node();
            let tracked child_owner = subtree.tracked_borrow_child(ii).tracked_borrow_value();
            let tracked parent_cell = cells.tracked_borrow(root_addr);
            proof {
                parent_owner.tracked_lemma_holds(parent_cell);
            }
            #[verus_spec(with Tracked(parent_owner), Tracked(child_owner), Tracked(&*regions),
                Tracked(&parent_cell.tracked_borrow_value().ptes))]
            sub_tree.entry(i)
        };
        let child_ref = {
            let tracked parent_owner = subtree.tracked_borrow_value().tracked_borrow_node();
            let tracked child_owner = subtree.tracked_borrow_child(ii).tracked_borrow_value();
            #[verus_spec(with Tracked(child_owner),
                Tracked(regions.tracked_borrow_slot_owner(child.node.inner.start_paddr_spec()).metadata_perm.tracked_borrow()),
                Tracked(&*regions))]
            child.to_ref()
        };
        proof {
            PageTableOwner::<C>::lemma_metaregion_sound_preserved_slot_owners_eq_subtree(
                child0,
                path_i,
                regions0,
                *regions,
            );
        }
        match child_ref {
            ChildRef::PageTable(pt) => {
                let ghost regions1 = *regions;
                let ghost guards_i = *guards;
                proof {
                    assert(child0.value().is_node());
                    assert(child0.subtree_satisfies(path_i, node_no_guard::<C>(guards0)));
                    assert(guards_i.unlocked(child0.value().node().slot_vaddr()));
                }
                proof_decl! {
                    let tracked child_obl: DropObligation<usize>;
                }
                // SAFETY: The caller ensures that the node is locked and the new guard is unique.
                let locked_pt = unsafe {
                    let tracked child_owner = subtree.tracked_borrow_child(
                        ii,
                    ).tracked_borrow_value().tracked_borrow_node();
                    #[verus_spec(with Tracked(guards))]
                    pt.make_guard_unchecked(rcu_guard)
                };
                let ghost guards1 = *guards;
                let ghost child_count = child_mappings(*subtree, path, ii).len();
                proof {
                    child_obl = locked_pt.tracked_redeem(guards);
                    assert forall|x: usize| #[trigger]
                        guards.guards.contains(x) == guards_i.guards.contains(x) by {
                        if guards_i.lock_held(x) {
                            assert(guards1.lock_held(x));
                        } else {
                            assert(guards_i.unlocked(x));
                        }
                    }
                    assert(guards.guards =~= guards_i.guards);
                    assert(guards.held == guards_i.held);
                    // No node below the child has a guard.
                    assert forall|j: int|
                        0 <= j < NR_ENTRIES && #[trigger] child0.has_child(j) implies child0.child(
                            j,
                        ).subtree_satisfies(child0.value().path.push_tail(j), node_no_guard::<C>(*guards)) by {
                        child0.lemma_subtree_satisfies_unroll_once(
                            path_i,
                            node_no_guard::<C>(guards0),
                            j,
                        );
                        assert(node_no_guard::<C>(*guards) == node_no_guard::<C>(guards0));
                    }
                    assert(PageTableOwner(child0).inv());
                    assert(child0.value().node().level() < root.node().level());
                    // The child's sub-tree is sound.
                    assert(child0.value().metaregion_sound(*regions));
                    assert forall|k: int|
                        0 <= k < NR_ENTRIES && #[trigger] child0.has_child(k) implies child0.child(
                            k,
                        ).subtree_satisfies(
                            child0.value().path.push_tail(k),
                            PageTableOwner::<C>::metaregion_sound_pred(*regions),
                        ) by {
                        child0.lemma_subtree_satisfies_unroll_once(
                            path_i,
                            PageTableOwner::<C>::metaregion_sound_pred(*regions),
                            k,
                        );
                    }
                    assert(detached_sound(child0, *regions));
                    assert(child_count == PageTableOwner(child0)@.mappings.len());
                }
                // SAFETY: The caller ensures that all the nodes in the sub-tree are locked and all
                // guards are forgotten.
                let frames_below = unsafe {
                    let ghost pre = *subtree;
                    let tracked c = subtree.tracked_borrow_mut_child(ii);
                    #[verus_spec(with Tracked(c), Tracked(cells), Tracked(guards), Tracked(regions),
                        Tracked(child_obl))]
                    let r = dfs_mark_stray_and_unlock(rcu_guard, locked_pt);
                    proof {
                        assert(subtree.children() =~= pre.children());
                    }
                    r
                };
                proof {
                    // Every cell removed is below the child, and so below the root.
                    assert forall|a: usize| #[trigger]
                        cells0.contains_key(a) && !cells.contains_key(a) implies addr_under::<C>(
                        regions0,
                        a,
                        path,
                    ) by {
                        if cells_i.contains_key(a) {
                            assert(addr_under::<C>(regions1, a, path_i));
                            assert forall|p: TreePath<NR_ENTRIES>| #[trigger]
                                regions0.slot_owners[frame_to_index(
                                    meta_to_frame(a),
                                )].paths_in_pt.contains(p) implies PageTableOwner::<
                                C,
                            >::is_prefix_of(path, p) by {
                                assert(PageTableOwner::<C>::is_prefix_of(path_i, p));
                                path.lemma_push_tail_len(ii);
                                assert forall|k: int| 0 <= k < path.len() implies path[k] == p[k] by {
                                    path.lemma_push_tail_index(ii);
                                    assert(path_i[k] == path[k]);
                                }
                            }
                        }
                    }
                    // The root keeps its cell: its slot records a path not below the child.
                    path.lemma_push_tail_len(ii);
                    let ridx = frame_to_index(root.meta_slot_paddr()->0);
                    assert(regions0.slot_owners[ridx].paths_in_pt.contains(root.path));
                    assert(!addr_under::<C>(regions0, root_addr, path_i));
                    assert(cells.contains_key(root_addr));
                    // The children not visited yet keep their cells.
                    assert forall|j: int|
                        #![trigger subtree.child(j)]
                        ii < j < NR_ENTRIES implies subtree.child(j).subtree_satisfies(
                        path.push_tail(j),
                        node_held::<C>(*cells),
                    ) by {
                        lemma_pt_at_child(PageTableOwner(*subtree), path, j);
                        PageTableOwner(*subtree).pt_inv_unroll(j);
                        subtree.lemma_subtree_satisfies_unroll_once(path, f_path, j);
                        path.lemma_push_tail_preserves_inv(j);
                        path.lemma_push_tail_len(j);
                        let pj = path.push_tail(j);
                        assert(!PageTableOwner::<C>::is_prefix_of(path_i, pj)) by {
                            path.lemma_push_tail_index(ii);
                            path.lemma_push_tail_index(j);
                            assert(path_i[path.len() as int] != pj[path.len() as int]);
                        }
                        lemma_subtree_held_agree(
                            subtree.child(j),
                            pj,
                            cells_i,
                            *cells,
                            regions0,
                            path_i,
                        );
                    }
                    // The children visited before stay unlocked.
                    assert forall|j: int|
                        #![trigger subtree.child(j)]
                        0 <= j < ii implies subtree.child(j).subtree_satisfies(
                        path.push_tail(j),
                        node_released::<C>(*cells),
                    ) by {
                        lemma_pt_at_child(PageTableOwner(*subtree), path, j);
                        lemma_subtree_released_shrink(
                            subtree.child(j),
                            path.push_tail(j),
                            cells_i,
                            *cells,
                        );
                    }
                    lemma_children_mappings_len_upto_mono(*subtree, path, ii + 1, NR_ENTRIES as int);
                }
                num_frames = num_frames + frames_below;
            },
            ChildRef::Frame(_, _, _) => {
                proof {
                    assert(child0.value().is_frame());
                    assert(child_mappings(*subtree, path, ii).len() == 1);
                    lemma_children_mappings_len_upto_mono(*subtree, path, ii + 1, NR_ENTRIES as int);
                    lemma_non_node_released(child0, path_i, *cells);
                }
                num_frames = num_frames + 1;
            },
            ChildRef::None => {
                proof {
                    assert(child0.value().is_absent());
                    assert(child_mappings(*subtree, path, ii) =~= Set::<Mapping>::empty());
                    lemma_non_node_released(child0, path_i, *cells);
                }
            },
        }
        i = i + 1;
    }

    let ghost cells1 = *cells;
    proof_decl! {
        let tracked root_cell = cells.tracked_remove(root_addr);
    }
    {
        let tracked node_owner = subtree.tracked_borrow_value().tracked_borrow_node();
        proof {
            node_owner.tracked_lemma_holds(&root_cell);
        }
        #[verus_spec(with Tracked(node_owner), Tracked(root_cell), Tracked(guards), Tracked(obl),
                Tracked(regions.tracked_borrow_slot_owner(sub_tree.inner.start_paddr_spec()).metadata_perm.tracked_borrow()))]
        sub_tree.unlock();
    }
    proof {
        assert(cells.dom() =~= guards.held.dom());
        assert forall|j: int|
            0 <= j < NR_ENTRIES && #[trigger] subtree.has_child(j) implies subtree.child(
            j,
        ).subtree_satisfies(path.push_tail(j), node_released::<C>(*cells)) by {
            lemma_pt_at_child(PageTableOwner(*subtree), path, j);
            lemma_subtree_released_shrink(subtree.child(j), path.push_tail(j), cells1, *cells);
        }
        assert(subtree.subtree_satisfies(path, node_released::<C>(*cells)));
        lemma_subtree_unlocked(*subtree, guards0, *guards, *cells);
    }
    num_frames
}

/// Spec-level ceiling division: `ceil(x / d)` for non-negative `x` and positive `d`.
pub open spec fn ceil_div(x: int, d: int) -> int
    recommends
        d > 0,
        x >= 0,
{
    (x + d - 1) / d
}

pub open spec fn idx_range_spec<C: PagingConstsTrait>(
    cur_node_level: PagingLevel,
    cur_node_va: Vaddr,
    va_start: Vaddr,
    va_end: Vaddr,
) -> (usize, usize) {
    let ps = page_size::<C>(cur_node_level) as int;
    let start_idx = (va_start - cur_node_va) / ps;
    let end_idx = ceil_div(va_end - cur_node_va, ps);
    (start_idx as usize, end_idx as usize)
}

#[verus_spec(ret =>
    requires
        1 <= cur_node_level <= C::NR_LEVELS,
        cur_node_va <= va_range.start < va_range.end
            <= cur_node_va + page_size::<C>((cur_node_level + 1) as PagingLevel),
        cur_node_va % page_size::<C>((cur_node_level + 1) as PagingLevel) == 0,
    ensures
        ret.start == idx_range_spec::<C>(cur_node_level, cur_node_va, va_range.start, va_range.end).0,
        ret.end == idx_range_spec::<C>(cur_node_level, cur_node_va, va_range.start, va_range.end).1,
        ret.start < ret.end <= nr_subpage_per_huge::<C>(),
)]
fn dfs_get_idx_range<C: PagingConstsTrait>(
    cur_node_level: PagingLevel,
    cur_node_va: Vaddr,
    va_range: &Range<Vaddr>,
) -> Range<usize> {
    proof {
        C::lemma_paging_consts_properties();
    }
    let ps = page_size::<C>(cur_node_level);
    let diff = va_range.end - cur_node_va;

    proof {
        use vstd::arithmetic::div_mod::*;

        use crate::specs::mm::page_table::cursor::page_size_lemmas::*;
        lemma_page_size_ge_base::<C>(cur_node_level);
        lemma_page_size_spec_values::<C>();
        lemma_page_size_next::<C>(cur_node_level);

        // diff + ps - 1 fits in usize: both <= page_size(5) = 2^48
    }

    let start_idx = (va_range.start - cur_node_va) / ps;
    let end_idx = (diff + ps - 1) / ps;

    proof {
        use vstd::arithmetic::div_mod::*;

        use crate::specs::mm::page_table::cursor::page_size_lemmas::*;

        let ai = ps as int;
        let xi = diff as int;
        let si = va_range.start - cur_node_va;

        // -- start_idx < end_idx --
        // start_idx * ps <= si < xi <= end_idx * ps, so start_idx < end_idx.
        // Unlike upstream's caller contract, `va_range.start` need not be
        // aligned to `ps`.
        assert(start_idx < end_idx) by {
            lemma_fundamental_div_mod(si, ai);
            lemma_fundamental_div_mod(xi + ai - 1, ai);
            let q1 = si / ai;
            let r1 = si % ai;
            let q2 = (xi + ai - 1) / ai;
            let r2 = (xi + ai - 1) % ai;
            assert(q1 < q2) by (nonlinear_arith)
                requires
                    si == ai * q1 + r1,
                    xi + ai - 1 == ai * q2 + r2,
                    0 <= r1 < ai,
                    0 <= r2 < ai,
                    0 <= si < xi,
                    ai > 0,
            ;
        };

        // A complete parent spans `fanout` entries, so rounding up stays in bounds.
        let fanout = nr_subpage_per_huge::<C>() as int;
        let psu = page_size::<C>((cur_node_level + 1) as PagingLevel) as int;
        assert(psu + ai - 1 == fanout * ai + (ai - 1)) by (nonlinear_arith)
            requires
                psu == fanout * ai,
        ;
        lemma_fundamental_div_mod_converse(psu + ai - 1, ai, fanout, ai - 1);
        lemma_div_is_ordered(xi + ai - 1, psu + ai - 1, ai);
    }

    start_idx..end_idx
}

} // verus!
