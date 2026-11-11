(** Connecting the finite cons probe's word reads to the store relation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProbe AguaLArenaProbeHit.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProbe AguaLArenaProbeHit.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStoreProbe.
Definition storeProbe s m t mt ex q hash :=
  probe (words m (tierA (slotArray s) t)) mt ex q (slotBase m t) (slotCount (slotArray s) m t)
    (slotStart (slotArray s) m t) (home hash (slotCount (slotArray s) m t)) (W 0).
Definition RecordMatch A (R:mem->word->word->A->Prop) mt m t key :=
  forall i a,R m t i a -> (mt i=true <-> a=key).
Definition QueryKey (KP:mem->word->word->word->Prop) mt m t ex q :=
  forall i K,KP m t i K -> (mt i=true -> K=q) /\ (ex=true -> K=q -> mt i=true).
Lemma store_probe_value s m t j :
  probeValue (words m (tierA (slotArray s) t)) (slotBase m t) (slotStart (slotArray s) m t) j=slotValue s m t j.
Proof. reflexivity. Qed.
Lemma store_probe_key s m t j :
  probeKey (words m (tierA (slotArray s) t)) (slotStart (slotArray s) m t) j=slotKey s m t j.
Proof. reflexivity. Qed.
Local Opaque U W sub add.
Lemma live_index v c : v<>W 0 -> U v<=Z.of_nat c -> U (sub v (W 1))<Z.of_nat c.
Proof.
  intros Nonzero Bound; pose proof (U_range v) as Range.
  assert (Positive:0<U v).
  { assert (U v<>0) by (intro Eq; apply Nonzero,U_injective; rewrite zero_unsigned; exact Eq); lia. }
  rewrite sub_unsigned,one_unsigned,Z.mod_small by lia; lia.
Qed.
Theorem store_probe_hit A D k s eq R hash KP m t tb mt ex q qhash key i j d :
  TierRelation A D k s eq R hash KP m t tb -> TierLayout s m t ->
  RecordMatch A R mt m t key -> QueryKey KP mt m t ex q ->
  storeProbe s m t mt ex q qhash=[W 1;i;j;d] ->
  find eq tb key=Some (decode (makeHandle s t i)).
Proof.
  intros Rel Layout Match Query Hit.
  destruct Rel as [Count [Cap [Room [Records [Forward [Back [SlotBounds [SlotKeys Reach]]]]]]]].
  destruct Layout as [_ [Minimum _]].
  assert (Home:U (home qhash (slotCount (slotArray s) m t))<U (slotCount (slotArray s) m t)).
  { apply home_bounded; lia. }
  unfold storeProbe in Hit.
  destruct (probe_hit _ mt ex q (slotBase m t) (slotCount (slotArray s) m t)
    (slotStart (slotArray s) m t) _ (W 0) i j d Home Hit)
    as [J [DStep [Nonzero [Index [Key Either]]]]].
  rewrite store_probe_value in Nonzero,Index; rewrite store_probe_key in Key.
  assert (IBound:U i<Z.of_nat (List.length (nodes tb))).
  { rewrite <-Index; apply live_index; [exact Nonzero|apply SlotBounds; exact J]. }
  assert (At:exists a,nth_error (nodes tb) (Z.to_nat (U i))=Some a).
  { destruct (nth_error (nodes tb) (Z.to_nat (U i))) eqn:E; [eauto|].
    apply nth_error_None in E; pose proof (U_range i); lia. }
  destruct At as [a At].
  assert (KPHere:KP m t i (slotKey s m t j)).
  { rewrite <-Index; apply SlotKeys; assumption. }
  assert (Matched:mt i=true).
  { destruct Either as [Exact|Matched]; [exact (proj2 (Query i (slotKey s m t j) KPHere) Exact Key)|exact Matched]. }
  assert (Same:a=key) by (apply (proj1 (Match i a (Records i a At))); exact Matched).
  subst a; exact (Forward i key At).
Qed.
Print Assumptions store_probe_hit.
End AguaLArenaStoreProbe.
