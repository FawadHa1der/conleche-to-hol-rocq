(** The complete decoded expression-ID table survives name/level graph growth.
    All leaf readers remain the defined readers of the new physical state. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaMemoLayout AguaLArenaNameStores AguaLArenaNameGraphExtension AguaLArenaNameMemorySyntax
 AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaExprGraph AguaLArenaExprBvarExtension
 AguaLArenaExprMeaningExtension AguaLArenaExprReaderExtension AguaLFrontExprTable AguaLFrontDecodedIds AguaLFrontTableFrame
 AguaLFrontFullMemoryExprTable AguaLFrontMixedLeafReaders.
Import X64Words AguaLArenaMemoLayout AguaLArenaNameStores AguaLArenaNameGraphExtension AguaLArenaNameMemorySyntax
 AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaExprGraph AguaLArenaExprBvarExtension
 AguaLArenaExprMeaningExtension AguaLArenaExprReaderExtension AguaLFrontExprTable AguaLFrontDecodedIds AguaLFrontTableFrame
 AguaLFrontFullMemoryExprTable AguaLFrontMixedLeafReaders.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMixedMemoryExprFrame.
Theorem mixed_memory_expr_meaning names names' levels levels' lists lists' graph graph' m final nf lf:
 NameStores names m->NameStores names' final->NameViewsExtend names names'->LevelViewsExtend levels levels'->
 UniverseListsObserved lists m->UniverseListsObserved lists' final->UniverseListViewsExtend lists lists'->ExprViewsExtend graph graph'->forall h value,
 FullMemoryExprMeaning levels graph m nf lf h value->FullMemoryExprMeaning levels' graph' final nf lf h value.
Proof.
 intros Before After Names Levels Obs Obs' Lists Exprs h value Meaning;unfold FullMemoryExprMeaning,FrontExprMeaning in *.
 eapply expr_denotes_readers.
 - exact(fun h value=>name_memory_syntax_extend names names' m final nf h value Before After Names).
 - exact(mixed_memory_level_readers names names' levels levels' m final nf lf Before After Names Levels).
 - exact(mixed_memory_list_readers names names' levels levels' lists lists' m final nf lf Before After Names Levels Obs Obs' Lists).
 - apply expr_denotes_extend with(before:=graph);assumption.
Qed.
Theorem mixed_memory_expr_table names names' levels levels' lists lists' graph graph' m final handles values:
 NameStores names m->NameStores names' final->NameViewsExtend names names'->LevelViewsExtend levels levels'->
 UniverseListsObserved lists m->UniverseListsObserved lists' final->UniverseListViewsExtend lists lists'->ExprViewsExtend graph graph'->
 FrontTableFrame 66(W 72)(MemoSchema 74(W 68))m final->
 FrontFullMemoryExprTable levels graph m handles values->FrontFullMemoryExprTable levels' graph' final handles values.
Proof.
 intros Before After Names Levels Obs Obs' Lists Exprs Frame[nf[lf[Table Decoded]]];exists nf,lf;split.
 - exact(front_table_frame_relation _ _ _ _ _ _ Frame Table).
 - apply decoded_ids_preserve with(decode:=FullMemoryExprMeaning levels graph m nf lf);[|exact Decoded].
   exact(mixed_memory_expr_meaning names names' levels levels' lists lists' graph graph' m final nf lf Before After Names Levels Obs Obs' Lists Exprs).
Qed.
End AguaLFrontMixedMemoryExprFrame.
Print Assumptions AguaLFrontMixedMemoryExprFrame.mixed_memory_expr_table.
