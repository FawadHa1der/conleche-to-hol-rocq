(** Numeric bounds retained from actual list probes. A decoded-handle
    equality alone is insufficient: the word may contain discarded high bits. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema
 AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaSlots
 AguaLArenaProbeHit AguaLArenaStoreProbe AguaLArenaUniverseListRelation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema
 AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaSlots
 AguaLArenaProbeHit AguaLArenaStoreProbe AguaLArenaUniverseListRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLUniverseListHandleBounds.
Local Opaque U W add sub.

Theorem count_bound m t rows:UniverseListTier m t rows->
 U(count(constructorSchema CLevels)m t)<=67108864.
Proof. intros[Count[Capacity Rest]];rewrite Count;exact Capacity. Qed.

Theorem probe_index m t rows offset length index slot distance:
 UniverseListTier m t rows->TierLayout(constructorSchema CLevels)m t->
 universeListProbe m t offset length=[W 1;index;slot;distance]->U index<67108864.
Proof.
 intros Rel Layout Hit.
 destruct Rel as[Count[Capacity[Room[Records[Forward[Back[SlotBounds Rest]]]]]]].
 destruct Layout as[_[Minimum RestLayout]].
 unfold universeListProbe,storeProbe in Hit.
 lazymatch type of Hit with
 | ?probe ?sl ?mt ?ex ?q ?base ?size ?start ?first ?step = _ =>
   assert(First:U first<U size)by(apply home_bounded;change(8<=U size)in Minimum;lia);
   pose proof(probe_hit sl mt ex q base size start first step index slot distance First Hit)as Probe
 end.
 destruct Probe as[Slot[Distance[Nonzero[Index RestHit]]]].
 rewrite store_probe_value in Nonzero,Index.
 assert(Bound:U index<Z.of_nat(List.length(nodes rows))).
 { rewrite <-Index;apply live_index;[exact Nonzero|apply SlotBounds;exact Slot]. }
 change(Z.of_nat(List.length(nodes rows))<=67108864)in Capacity;lia.
Qed.

Theorem add_fit base index:U base<=2147483648->U index<=67108864->U(add base index)<hmodulus.
Proof.
 intros Base Index;pose proof(U_range base);pose proof(U_range index).
 rewrite add_unsigned,Z.mod_small;unfold hmodulus,wordModulus in *;lia.
Qed.
End AguaLUniverseListHandleBounds.
Print Assumptions AguaLUniverseListHandleBounds.probe_index.
Print Assumptions AguaLUniverseListHandleBounds.add_fit.
