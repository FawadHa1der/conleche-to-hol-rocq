(** Successful workspace allocation preserves both physical hoist memo
    relations and the observed expression graph, with no new memo premise. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation AguaLHoistMemoRelation AguaLHoistFrame
 AguaLHoistExprFrame AguaLHoistExecutionState AguaLAllocationFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation AguaLHoistMemoRelation AguaLHoistFrame
 AguaLHoistExecutionState AguaLAllocationFrame.
Unset Implicit Arguments.
Module AguaLAllocationReady.
Theorem sparse schema before after table:
 memoArray schema<>1%nat->memoArray schema<>200%nat->memoControl schema<>W 200->
 AllocationFrame before after->HoistSparseRelation schema before table->HoistSparseRelation schema after table.
Proof.
 intros Control Workspace Counter Frame Relation.
 eapply(memo_frame_relation word word schema hoistWordCodec HoistWordValue before after table).
 - split.
   + apply(allocation_arrays _ _ Frame);intro Same;apply(f_equal arr)in Same;cbn[arr tier0]in Same;congruence.
   + split;[exact(allocation_controls _ _ Frame _ Counter)|apply(hoist_frame_sizes _ _(allocation_hoist _ _ Frame))].
 - intros stored value Meaning;exact Meaning.
 - exact Relation.
Qed.
Theorem ready graph nameTable table seen before after:
 AllocationFrame before after->Ready graph nameTable table seen before->Ready graph nameTable table seen after.
Proof.
 intros Frame[Seen[Meaning[Names Graph]]];split.
 - apply(sparse(MemoSchema 75(W 73))before after table);try exact Frame;try exact Seen;discriminate.
 - split;[exact Meaning|split].
   + apply(sparse(MemoSchema 76(W 75))before after nameTable);try exact Frame;try exact Names;discriminate.
   + exact(AguaLHoistExprFrame.observed graph before after(allocation_hoist _ _ Frame)Graph).
Qed.
End AguaLAllocationReady.
Print Assumptions AguaLAllocationReady.ready.
