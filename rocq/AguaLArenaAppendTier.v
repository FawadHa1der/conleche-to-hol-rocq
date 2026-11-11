(** Full one-tier logical store relation after the concrete append writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaAppend AguaLArenaAppendControl
  AguaLArenaAppendContracts AguaLArenaAppendFrames AguaLArenaAppendTable AguaLArenaAppendSlotInvariant.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaAppend AguaLArenaAppendControl
  AguaLArenaAppendContracts AguaLArenaAppendFrames AguaLArenaAppendTable AguaLArenaAppendSlotInvariant.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAppendTier.
Local Opaque U W add mul sub eqb.
Theorem append_tier_relation A D k s eq R hash KP m t tb vs j q qhash key dd distance :
  SchemaWF s -> EqbLaw eq -> U t<2 -> TierLayout s m t ->
  TierRelation A D k s eq R hash KP m t tb ->
  RecordFrame A s R hash -> KeyFrame s hash KP -> NewRecord A s R hash KP m vs key qhash q ->
  PushRoom s m t -> (t=W 0 -> readWord m (tier0 1) (W 1)=W 0) ->
  U (countAddress s)+2<=Z.of_nat (List.length (words m (tier0 1))) ->
  U (readWord m (tier0 1) (W 62))<4611686022722355200 ->
  Z.of_nat (List.length vs)=U (recordWidth s) -> find eq tb key=None ->
  U j<U (slotCount (slotArray s) m t) -> slotValue s m t j=W 0 ->
  j=walk (slotCount (slotArray s) m t) (home qhash (slotCount (slotArray s) m t)) distance ->
  (forall e,(e<distance)%nat -> slotValue s m t
    (walk (slotCount (slotArray s) m t) (home qhash (slotCount (slotArray s) m t)) e)<>W 0) ->
  TierRelation A D k s eq R hash KP (appendRecord s m t vs j (count s m t) q) t
    (push eq tb key dd (decode (makeHandle s t (count s m t)))).
Proof.
  intros WF Law T Layout Rel RF KF New Room Closed Ctl Base Length Miss J Free Position Before.
  destruct (New t j T Room Closed) as [NewRec [NewHash NewKey]].
  destruct Room as [Capacity Room].
  destruct Rel as [Count [Cap [OldRoom [Records [Forward [Back Slots]]]]]].
  assert (Small:U (count s m t)<1073741824).
  { unfold nodeCapacity in Capacity; destruct (wideRecords s); lia. }
  assert (OldFrames:forall i,U i<Z.of_nat (List.length (nodes tb)) ->
    (forall a,R m t i a -> R (appendRecord s m t vs j (count s m t) q) t i a) /\
    hash (appendRecord s m t vs j (count s m t) q) t i=hash m t i /\
    (forall key,KP m t i key -> KP (appendRecord s m t vs j (count s m t) q) t i key)).
  { intros i I; apply append_old_record_frame; try assumption; rewrite Count; exact I. }
  destruct (append_table_maps A D k s eq tb t (count s m t) key dd WF Law T Capacity Count Forward Back Miss)
    as [ForwardNew BackNew].
  unfold TierRelation; rewrite push_size; split.
  - rewrite append_count by (try assumption; apply count_address_bound; assumption).
    rewrite add_unsigned,one_unsigned,Z.mod_small; [rewrite Count,Nat2Z.inj_succ; lia|].
    pose proof (U_range (count s m t)); unfold wordModulus; lia.
  - split; [rewrite Nat2Z.inj_succ; lia|split].
    + rewrite append_size,Nat2Z.inj_succ; rewrite Count in Room; exact Room.
    + split.
      * intros i a At; rewrite push_nodes in At.
        destruct (node_push_cases A (nodes tb) key (Z.to_nat (U i)) a At) as [[Inside Old]|[Last Same]].
        -- apply (proj1 (OldFrames i ltac:(pose proof (U_range i); lia))); apply Records; exact Old.
        -- subst a; assert (Index:i=count s m t) by (apply U_injective; pose proof (U_range i); lia).
           subst i; exact NewRec.
      * split; [exact ForwardNew|split; [exact BackNew|]].
        apply append_slots_invariant with (qhash:=qhash) (distance:=distance); try assumption.
        -- intros i I; exact (proj1 (proj2 (OldFrames i I))).
        -- intros i K I Key; exact (proj2 (proj2 (OldFrames i I)) K Key).
Qed.
Print Assumptions append_tier_relation.
End AguaLArenaAppendTier.
