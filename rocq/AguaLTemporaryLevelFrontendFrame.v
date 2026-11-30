(** The exact temporary-level footprint preserves all persistent expression,
    literal, pool and source-ID storage needed by later validator calls. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaMemoLayout
 AguaLWordStoreFrame AguaLTemporaryLevelMemory AguaLTemporaryLevelStores AguaLFrontTableFrame AguaLFrontNonExprFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaMemoLayout
 AguaLWordStoreFrame AguaLTemporaryLevelMemory AguaLTemporaryLevelStores AguaLFrontTableFrame AguaLFrontNonExprFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTemporaryLevelFrontendFrame.
Theorem temporary_level_table_frame array counter sparse stamp m final:
 array<>1%nat->array<>192%nat->sparse<>1%nat->sparse<>192%nat->counter<>W 192->stamp<>W 192->
 TemporaryLevelFrame m final->FrontTableFrame array counter(MemoSchema sparse stamp)m final.
Proof.
 intros A B C D Counter Stamp Frame;constructor.
 - apply temporary_level_array;assumption.
 - apply(temporary_level_control _ _ Frame);exact Counter.
 - split;[apply temporary_level_array;assumption|split].
   + apply(temporary_level_control _ _ Frame);exact Stamp.
   + exact(word_store_sizes _ _ _(temporary_level_arrays _ _ Frame)(tier0 1)).
Qed.
Theorem temporary_level_nonexpr_frame m final:TemporaryLevelFrame m final->NonExprFrame m final.
Proof.
 intro Frame;constructor.
 - intros c _;apply temporary_level_store_frame;exact Frame.
 - intros a Which;apply temporary_level_array;try exact Frame;
   destruct Which as[H|[H|[H|[H|H]]]];rewrite H;discriminate.
 - unfold poolTop;apply(temporary_level_control _ _ Frame);discriminate.
 - apply temporary_level_table_frame;try exact Frame;discriminate.
Qed.
End AguaLTemporaryLevelFrontendFrame.
Print Assumptions AguaLTemporaryLevelFrontendFrame.temporary_level_nonexpr_frame.
