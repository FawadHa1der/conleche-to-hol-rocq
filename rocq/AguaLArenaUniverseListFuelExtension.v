(** Finite concrete list decoding is monotone in the name/level budgets.
    This lets a constant and its universe list share one concrete reader. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import X64Words AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax
 AguaLArenaLevelFuelExtension AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax.
Import X64Words AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax
 AguaLArenaLevelFuelExtension AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax.
Unset Implicit Arguments.
Module AguaLArenaUniverseListFuelExtension.
Theorem memory_universe_list_mono names levels m nf lf nf' lf':NameStores names m->
 (nf<=nf')%nat->(lf<=lf')%nat->forall h us,
 denoteMemoryUniverseList levels m nf lf h=Some us->denoteMemoryUniverseList levels m nf' lf' h=Some us.
Proof.
 intros Names NF LF h us;unfold denoteMemoryUniverseList.
 destruct(physicalUniverseListView m h)as[handles|];[|discriminate].
 apply read_universe_handles_preserved.
 exact(memory_level_fuel_frame names levels m m nf lf nf' lf' Names Names NF LF).
Qed.
End AguaLArenaUniverseListFuelExtension.
Print Assumptions AguaLArenaUniverseListFuelExtension.memory_universe_list_mono.
