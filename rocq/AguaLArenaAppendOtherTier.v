(** The other tier's complete store relation survives the exact append. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaAppend
  AguaLArenaAppendFields AguaLArenaAppendLayout AguaLArenaAppendSlots AguaLArenaAppendContracts
  AguaLArenaAppendFrames AguaLArenaAppendOtherCount.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaAppend
  AguaLArenaAppendFields AguaLArenaAppendLayout AguaLArenaAppendSlots AguaLArenaAppendContracts
  AguaLArenaAppendFrames AguaLArenaAppendOtherCount.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAppendOtherTier.
Local Opaque U W add mul sub eqb.
Theorem append_other_tier A D k s eq R hash KP m t u tb vs j c q :
  SchemaWF s -> U t<2 -> U u<2 -> t<>u -> U c<nodeCapacity s ->
  TierLayout s m t -> U j<U (slotCount (slotArray s) m t) ->
  Z.of_nat (List.length vs)=U (recordWidth s) ->
  RecordFrame A s R hash -> KeyFrame s hash KP ->
  TierRelation A D k s eq R hash KP m u tb ->
  TierRelation A D k s eq R hash KP (appendRecord s m t vs j c q) u tb.
Proof.
  intros WF T V Different C Layout J Length RF KF [Count [Cap [Room [Records [Forward [Back [Bounds [Keys Reach]]]]]]]].
  assert (SmallC:U c<1073741824) by (unfold nodeCapacity in C; destruct (wideRecords s); lia).
  assert (Frames:forall i,U i<Z.of_nat (List.length (nodes tb)) ->
    (forall a,R m u i a -> R (appendRecord s m t vs j c q) u i a) /\
    hash (appendRecord s m t vs j c q) u i=hash m u i /\
    (forall key,KP m u i key -> KP (appendRecord s m t vs j c q) u i key)).
  { intros i I; assert (SmallI:U i<1073741824) by (unfold nodeCapacity in Cap; destruct (wideRecords s); lia).
    assert (Fields:forall f,U f<U (recordWidth s) -> field s (appendRecord s m t vs j c q) u i f=field s m u i f).
    { intros f F; apply append_field_old; try assumption; [lia|left; congruence]. }
    destruct (RF m (appendRecord s m t vs j c q) u i (append_outside s m t vs j c q WF T) Fields) as [Rec Hash].
    split; [exact Rec|split; [exact Hash|apply KF; assumption]]. }
  pose proof (proj1 (append_slot_metadata s m t u vs j c q WF T V Layout J)) as NNew.
  unfold TierRelation; rewrite append_count_other,append_size by assumption; split; [exact Count|].
  split; [exact Cap|split; [exact Room|split]].
  - intros i a At; apply (proj1 (Frames i ltac:(assert (B:(Z.to_nat (U i)<List.length (nodes tb))%nat) by
      (apply nth_error_Some; rewrite At; discriminate); pose proof (U_range i); lia))); apply Records; exact At.
  - split; [exact Forward|split; [exact Back|]].
    unfold SlotsOK; rewrite NNew; split.
    + intros l L; rewrite append_slot_value_other by assumption; apply Bounds; exact L.
    + split.
      * intros l L Live; rewrite append_slot_value_other in Live|-* by assumption;
          rewrite append_slot_key_other by assumption.
        apply (proj2 (proj2 (Frames _ (live_index _ _ Live (Bounds l L))))); apply Keys; assumption.
      * intros i I; rewrite (proj1 (proj2 (Frames i I))).
        destruct (Reach i I) as [d [At Before]]; exists d; split.
        -- rewrite append_slot_value_other by assumption; exact At.
        -- intros e E; rewrite append_slot_value_other by assumption; apply Before; exact E.
Qed.
Print Assumptions append_other_tier.
End AguaLArenaAppendOtherTier.
