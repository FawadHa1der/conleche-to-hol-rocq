(** Physical list readback after interning uses the same finite concrete
    level/name decoder, transported through unchanged shared arenas. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import X64Words AguaLArenaNameLevelState AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLArenaUniverseListSyntax AguaLArenaUniverseListPhysical
 AguaLArenaExtraConstructorFrame AguaLArenaSchemas AguaLFrontUniverseListMemoryFrame.
Import ListNotations X64Words AguaLArenaNameLevelState AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLArenaUniverseListSyntax AguaLArenaUniverseListPhysical
 AguaLArenaExtraConstructorFrame AguaLArenaSchemas AguaLFrontUniverseListMemoryFrame.
Unset Implicit Arguments.
Module AguaLFrontUniverseListMeaningFrame.
Theorem universe_list_meaning_frame names levels m mf handles values nf lf:
 NameLevelState names levels m->ExtraConstructorFrame CLevels 58 m mf->
 readUniverseHandles(denoteSyntaxLevel(denoteMemorySyntaxName m nf)levels lf)handles=Some values->
 readUniverseHandles(denoteSyntaxLevel(denoteMemorySyntaxName mf nf)levels lf)handles=Some values.
Proof.
 intros State Frame Read;pose proof(universe_list_extra_name_level_state names levels m mf Frame State)as Final.
 eapply read_universe_handles_preserved;[|exact Read].
 exact(memory_level_fuel_frame names levels m mf nf lf nf lf(state_names _ _ _ State)(state_names _ _ _ Final)
  (Nat.le_refl _)(Nat.le_refl _)).
Qed.
Theorem universe_list_intern_meaning names levels m mf h handles values nf lf:
 NameLevelState names levels m->ExtraConstructorFrame CLevels 58 m mf->
 physicalUniverseListView mf h=Some handles->
 readUniverseHandles(denoteSyntaxLevel(denoteMemorySyntaxName m nf)levels lf)handles=Some values->
 denoteMemoryUniverseList levels mf nf lf h=Some values.
Proof.
 intros State Frame View Read;unfold denoteMemoryUniverseList;rewrite View.
 exact(universe_list_meaning_frame names levels m mf handles values nf lf State Frame Read).
Qed.
End AguaLFrontUniverseListMeaningFrame.
Print Assumptions AguaLFrontUniverseListMeaningFrame.universe_list_intern_meaning.
