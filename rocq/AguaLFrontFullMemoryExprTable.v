(** Source expression IDs with all leaf readers fixed to the concrete
    memory. There is no externally supplied universe-list decoder. *)
From ConLeche Require Import Syntax X64Words AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax
 AguaLArenaLevelFuelExtension AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax
 AguaLArenaUniverseListMemoryExtension AguaLArenaExprGraph AguaLArenaExprBvarExtension AguaLArenaExprMeaningExtension
 AguaLArenaExprReaderExtension AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprMemoryReadback AguaLArenaExprSyntax
 AguaLArenaFullExprMemory AguaLFrontExprTable AguaLFrontDecodedIds.
Import X64Words AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax
 AguaLArenaLevelFuelExtension AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax
 AguaLArenaUniverseListMemoryExtension AguaLArenaExprGraph AguaLArenaExprBvarExtension AguaLArenaExprMeaningExtension
 AguaLArenaExprReaderExtension AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprMemoryReadback AguaLArenaExprSyntax
 AguaLArenaFullExprMemory AguaLFrontExprTable AguaLFrontDecodedIds.
Unset Implicit Arguments.
Module AguaLFrontFullMemoryExprTable.
Definition FullMemoryExprMeaning levels graph m nf lf:=FrontExprMeaning(denoteMemorySyntaxName m nf)
 (denoteSyntaxLevel(denoteMemorySyntaxName m nf)levels lf)(denoteMemoryUniverseList levels m nf lf)graph.
Definition FrontFullMemoryExprTable levels graph m handles values:=exists nf lf,
 FrontExprTable(denoteMemorySyntaxName m nf)(denoteSyntaxLevel(denoteMemorySyntaxName m nf)levels lf)
 (denoteMemoryUniverseList levels m nf lf)graph m handles values.
Theorem full_memory_expr_readback levels graph m nf lf fuel h value:
 ExprObserved graph m->denoteFullMemoryExpr levels m nf lf fuel h=Some value->
 FullMemoryExprMeaning levels graph m nf lf h value.
Proof.
 intros Observed Read;unfold denoteFullMemoryExpr in Read;rewrite(expr_memory_readback _ _ _ _ _ graph m Observed fuel h)in Read.
 apply syntax_expr_sound with(fuel:=fuel);exact Read.
Qed.
Theorem full_memory_expr_meaning_extend names levels lists lists' graph graph' m final nf lf nf' lf':
 NameStores names m->NameStores names final->UniverseListsObserved lists m->UniverseListsObserved lists' final->
 UniverseListViewsExtend lists lists'->ExprViewsExtend graph graph'->(nf<=nf')%nat->(lf<=lf')%nat->forall h value,
 FullMemoryExprMeaning levels graph m nf lf h value->FullMemoryExprMeaning levels graph' final nf' lf' h value.
Proof.
 intros Before After Obs Obs' Lists Exprs NF LF h value Meaning;unfold FullMemoryExprMeaning,FrontExprMeaning in *.
 eapply expr_denotes_readers.
 - exact(memory_name_fuel_frame names m final nf nf' Before After NF).
 - exact(memory_level_fuel_frame names levels m final nf lf nf' lf' Before After NF LF).
 - exact(memory_universe_list_extend names levels lists lists' m final nf lf nf' lf' Before After Obs Obs' Lists NF LF).
 - apply expr_denotes_extend with(before:=graph);assumption.
Qed.
Theorem full_memory_expr_decoded_extend names levels lists lists' graph graph' m final nf lf nf' lf' handles values:
 NameStores names m->NameStores names final->UniverseListsObserved lists m->UniverseListsObserved lists' final->
 UniverseListViewsExtend lists lists'->ExprViewsExtend graph graph'->(nf<=nf')%nat->(lf<=lf')%nat->
 DecodedIdTable(FullMemoryExprMeaning levels graph m nf lf)handles values->
 DecodedIdTable(FullMemoryExprMeaning levels graph' final nf' lf')handles values.
Proof.
 intros Before After Obs Obs' Lists Exprs NF LF;apply decoded_ids_preserve.
 exact(full_memory_expr_meaning_extend names levels lists lists' graph graph' m final nf lf nf' lf' Before After Obs Obs' Lists Exprs NF LF).
Qed.
End AguaLFrontFullMemoryExprTable.
Print Assumptions AguaLFrontFullMemoryExprTable.full_memory_expr_readback.
Print Assumptions AguaLFrontFullMemoryExprTable.full_memory_expr_decoded_extend.
