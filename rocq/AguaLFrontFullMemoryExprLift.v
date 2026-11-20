(** Replace the previously explicit list-reader parameter with concrete final
    memory after an existing frontend proof. Finite decoding budgets are joined
    for the initial list reads and the final name/level reads. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax AguaLArenaUniverseListMemoryExtension
 AguaLArenaExprGraph AguaLArenaExprBvarExtension AguaLArenaExprMeaningExtension AguaLArenaExprReaderExtension
 AguaLFrontDecodedIds AguaLFrontExprTable AguaLFrontMemoryExprTable AguaLFrontFullMemoryExprTable.
Import AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax AguaLArenaUniverseListMemoryExtension
 AguaLArenaExprGraph AguaLArenaExprBvarExtension AguaLArenaExprMeaningExtension AguaLArenaExprReaderExtension
 AguaLFrontDecodedIds AguaLFrontExprTable AguaLFrontMemoryExprTable AguaLFrontFullMemoryExprTable.
Unset Implicit Arguments.
Module AguaLFrontFullMemoryExprLift.
Theorem full_memory_expr_lift names levels lists lists' graph graph' m final nf lf handles values:
 NameStores names m->NameStores names final->UniverseListsObserved lists m->UniverseListsObserved lists' final->
 UniverseListViewsExtend lists lists'->ExprViewsExtend graph graph'->
 FrontMemoryExprTable levels(denoteMemoryUniverseList levels m nf lf)graph final handles values->
 FrontFullMemoryExprTable levels graph' final handles values.
Proof.
 intros Before After Obs Obs' Lists Exprs[nf'[lf'[Table Decoded]]];exists(Nat.max nf nf'),(Nat.max lf lf');split;[exact Table|].
 apply decoded_ids_preserve with(decode:=MemoryExprMeaning levels(denoteMemoryUniverseList levels m nf lf)graph final nf' lf');[|exact Decoded].
 intros h value Meaning;unfold MemoryExprMeaning,FullMemoryExprMeaning,FrontExprMeaning in *.
 eapply expr_denotes_readers.
 - exact(memory_name_fuel_frame names final final nf' (Nat.max nf nf')After After(Nat.le_max_r _ _)).
 - exact(memory_level_fuel_frame names levels final final nf' lf'(Nat.max nf nf')(Nat.max lf lf')After After(Nat.le_max_r _ _)(Nat.le_max_r _ _)).
 - exact(memory_universe_list_extend names levels lists lists' m final nf lf(Nat.max nf nf')(Nat.max lf lf')Before After Obs Obs' Lists(Nat.le_max_l _ _)(Nat.le_max_l _ _)).
 - apply expr_denotes_extend with(before:=graph);assumption.
Qed.
End AguaLFrontFullMemoryExprLift.
Print Assumptions AguaLFrontFullMemoryExprLift.full_memory_expr_lift.
