(** Expression source tables with defined concrete name and level readers.
    A common finite fuel is existentially stored for the finite table; the
    universe-list interface remains explicit until its own hydration proof. *)
From ConLeche Require Import Syntax X64Words AguaLArenaExprGraph AguaLArenaExprBvarExtension AguaLArenaExprDenotation
 AguaLArenaExprMeaningExtension AguaLArenaExprReaderExtension AguaLArenaNameStores AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLFrontExprTable AguaLFrontDecodedIds.
Import X64Words AguaLArenaExprGraph AguaLArenaExprBvarExtension AguaLArenaExprDenotation
 AguaLArenaExprMeaningExtension AguaLArenaExprReaderExtension AguaLArenaNameStores AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLFrontExprTable AguaLFrontDecodedIds.
Unset Implicit Arguments.
Module AguaLFrontMemoryExprTable.
Definition MemoryExprMeaning levels lists graph m nameFuel levelFuel:=
 FrontExprMeaning(denoteMemorySyntaxName m nameFuel)(denoteSyntaxLevel(denoteMemorySyntaxName m nameFuel)levels levelFuel)lists graph.
Definition FrontMemoryExprTable levels lists graph m handles values:=exists nameFuel levelFuel,
 FrontExprTable(denoteMemorySyntaxName m nameFuel)(denoteSyntaxLevel(denoteMemorySyntaxName m nameFuel)levels levelFuel)lists graph m handles values.
Theorem memory_expr_meaning_extend names levels lists graph graph' m mf nameFuel levelFuel nextNameFuel nextLevelFuel:
 NameStores names m->NameStores names mf->ExprViewsExtend graph graph'->
 (nameFuel<=nextNameFuel)%nat->(levelFuel<=nextLevelFuel)%nat->forall h value,
 MemoryExprMeaning levels lists graph m nameFuel levelFuel h value->
 MemoryExprMeaning levels lists graph' mf nextNameFuel nextLevelFuel h value.
Proof.
 intros Before After Views Names Levels h value Meaning;unfold MemoryExprMeaning,FrontExprMeaning in *.
 apply expr_denotes_readers with(names:=denoteMemorySyntaxName m nameFuel)
 (levels:=denoteSyntaxLevel(denoteMemorySyntaxName m nameFuel)levels levelFuel)(lists:=lists).
 - exact(memory_name_fuel_frame names m mf nameFuel nextNameFuel Before After Names).
 - exact(memory_level_fuel_frame names levels m mf nameFuel levelFuel nextNameFuel nextLevelFuel Before After Names Levels).
 - intros x v Read;exact Read.
 - apply expr_denotes_extend with(before:=graph);assumption.
Qed.
Theorem memory_expr_decoded_extend names levels lists graph graph' m mf nameFuel levelFuel nextNameFuel nextLevelFuel handles values:
 NameStores names m->NameStores names mf->ExprViewsExtend graph graph'->
 (nameFuel<=nextNameFuel)%nat->(levelFuel<=nextLevelFuel)%nat->
 DecodedIdTable(MemoryExprMeaning levels lists graph m nameFuel levelFuel)handles values->
 DecodedIdTable(MemoryExprMeaning levels lists graph' mf nextNameFuel nextLevelFuel)handles values.
Proof.
 intros Before After Views Names Levels;apply decoded_ids_preserve.
 exact(memory_expr_meaning_extend names levels lists graph graph' m mf nameFuel levelFuel nextNameFuel nextLevelFuel Before After Views Names Levels).
Qed.
End AguaLFrontMemoryExprTable.
Print Assumptions AguaLFrontMemoryExprTable.memory_expr_decoded_extend.
