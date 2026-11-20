(** Physical universe-list semantics survives graph extension and larger
    finite name/level reader budgets in the preserved shared arena. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import X64Words AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax
 AguaLArenaLevelFuelExtension AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax.
Import X64Words AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax
 AguaLArenaLevelFuelExtension AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax.
Unset Implicit Arguments.
Module AguaLArenaUniverseListMemoryExtension.
Theorem memory_universe_list_extend names levels lists lists' m final nf lf nf' lf':
 NameStores names m->NameStores names final->UniverseListsObserved lists m->UniverseListsObserved lists' final->
 UniverseListViewsExtend lists lists'->(nf<=nf')%nat->(lf<=lf')%nat->forall h us,
 denoteMemoryUniverseList levels m nf lf h=Some us->denoteMemoryUniverseList levels final nf' lf' h=Some us.
Proof.
 intros Before After Obs Obs' Extend NF LF h us Meaning.
 rewrite(universe_list_syntax_readback lists levels m nf lf h Obs)in Meaning.
 rewrite(universe_list_syntax_readback lists' levels final nf' lf' h Obs').
 eapply universe_list_syntax_extend;[exact Extend| |exact Meaning].
 exact(memory_level_fuel_frame names levels m final nf lf nf' lf' Before After NF LF).
Qed.
End AguaLArenaUniverseListMemoryExtension.
Print Assumptions AguaLArenaUniverseListMemoryExtension.memory_universe_list_extend.
