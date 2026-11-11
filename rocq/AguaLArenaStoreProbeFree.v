(** The returned free slot is inside the actual tier's layout. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaProbe AguaLArenaProbeMiss AguaLArenaStoreProbe.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaProbe AguaLArenaProbeMiss AguaLArenaStoreProbe.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStoreProbeFree.
Local Opaque U W probe.
Theorem store_probe_free_slot s m t mt ex q qhash j d : TierLayout s m t ->
  storeProbe s m t mt ex q qhash=[W 0;W 0;j;d] ->
  U j<U (slotCount (slotArray s) m t) /\ slotValue s m t j=W 0.
Proof.
  intros [_ [Minimum _]] Probe; unfold storeProbe in Probe.
  destruct (probe_miss _ mt ex q (slotBase m t) (slotCount (slotArray s) m t)
    (slotStart (slotArray s) m t) _ (W 0) j d Probe) as [distance [Position [Steps [Free Earlier]]]].
  split; [rewrite Position; apply walk_bounded,home_bounded; lia|exact Free].
Qed.
End AguaLArenaStoreProbeFree.
