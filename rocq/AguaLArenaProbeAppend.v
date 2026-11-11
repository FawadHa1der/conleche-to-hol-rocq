(** Exact finite probe miss followed by the concrete append preserves TierRelation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProbe AguaLArenaProbeMiss
  AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendTier.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProbe AguaLArenaProbeMiss
  AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendTier.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaProbeAppend.
Local Opaque U W add mul sub probe.
Theorem probe_append_tier A D k s eq R hash KP m t tb mt ex q qhash key j d vs dd :
  SchemaWF s -> EqbLaw eq -> U t<2 -> TierLayout s m t ->
  TierRelation A D k s eq R hash KP m t tb ->
  RecordFrame A s R hash -> KeyFrame s hash KP -> NewRecord A s R hash KP m vs key qhash q ->
  RecordMatch A R mt m t key -> QueryKey KP mt m t ex q ->
  (forall i,mt i=true -> hash m t i=qhash) ->
  storeProbe s m t mt ex q qhash=[W 0;W 0;j;d] ->
  PushRoom s m t -> (t=W 0 -> readWord m (tier0 1) (W 1)=W 0) ->
  U (countAddress s)+2<=Z.of_nat (List.length (words m (tier0 1))) ->
  U (readWord m (tier0 1) (W 62))<4611686022722355200 ->
  Z.of_nat (List.length vs)=U (recordWidth s) ->
  TierRelation A D k s eq R hash KP (appendRecord s m t vs j (count s m t) q) t
    (push eq tb key dd (decode (makeHandle s t (count s m t)))).
Proof.
  intros WF Law T Layout Rel RF KF New Match Query Hash Probe Room Closed Ctl Base Length.
  pose proof (store_probe_miss A D k s eq R hash KP m t tb mt ex q qhash key j d Rel Layout Match Query Hash Probe) as Miss.
  unfold storeProbe in Probe.
  destruct (probe_miss _ mt ex q (slotBase m t) (slotCount (slotArray s) m t)
    (slotStart (slotArray s) m t) _ (W 0) j d Probe) as [distance [Position [Steps [Free Earlier]]]].
  rewrite store_probe_value in Free.
  apply append_tier_relation with (qhash:=qhash) (distance:=distance); try assumption.
  - rewrite Position; apply walk_bounded,home_bounded; destruct Layout as [_ [Minimum _]]; lia.
  - intros e E; exact (proj1 (Earlier e E)).
Qed.
Print Assumptions probe_append_tier.
End AguaLArenaProbeAppend.
