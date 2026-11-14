(** Appending pool bytes preserves complete hash-cons stores when each occupied
    record keeps its semantic value. Record preservation only needs live indices. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProtectedMemory
  AguaLArenaProtectedObservations AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProtectedMemory AguaLArenaProtectedObservations
  AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStringStoreFrame.
Local Opaque U W.
Theorem string_frame_tier A D k d eq R hash KP m mf t tb : U t<2 -> StringWriteFrame m mf ->
  (forall i a,U i<U(count(constructorSchema d)m t) -> R m t i a -> R mf t i a) -> (forall i,hash mf t i=hash m t i) ->
  (forall i key,KP m t i key -> KP mf t i key) ->
  TierRelation A D k (constructorSchema d) eq R hash KP m t tb ->
  TierRelation A D k (constructorSchema d) eq R hash KP mf t tb.
Proof.
  intros T Frame RecordsFrame HashFrame KeysFrame
    [Count [Cap [Room [Records [Forward [Back [Bounds [Keys Reach]]]]]]]].
  assert (Slots:slotCount (slotArray (constructorSchema d)) mf t=slotCount (slotArray (constructorSchema d)) m t).
  { unfold slotCount,readWord; rewrite (proj2 (string_constructor_arrays d m mf t Frame)); reflexivity. }
  unfold TierRelation; rewrite (string_constructor_count d m mf t T Frame),
    (string_frame_sizes _ _ Frame); split; [exact Count|]; split; [exact Cap|]; split; [exact Room|].
  split.
  { intros i a At;apply RecordsFrame;[|apply Records;exact At].
    rewrite Count;assert(Inside:(Z.to_nat(U i)<List.length(nodes tb))%nat).
    { apply nth_error_Some;rewrite At;discriminate. }
    pose proof(U_range i);lia. }
  split; [exact Forward|]; split; [exact Back|].
  unfold SlotsOK; rewrite Slots; split.
  - intros j J; rewrite (proj1 (string_constructor_slot d m mf t j Frame));apply Bounds;exact J.
  - split.
    + intros j J Nonzero; rewrite (proj1 (string_constructor_slot d m mf t j Frame)) in Nonzero|-*.
      rewrite (proj2 (string_constructor_slot d m mf t j Frame));apply KeysFrame;apply Keys;assumption.
    + intros i I; rewrite HashFrame; destruct (Reach i I) as [distance [At Before]].
      exists distance; split.
      * rewrite (proj1 (string_constructor_slot d m mf t _ Frame));exact At.
      * intros e E; rewrite (proj1 (string_constructor_slot d m mf t _ Frame));apply Before;exact E.
Qed.
Theorem string_frame_store A D k d eq R hash KP m mf on persistent scratch : StringWriteFrame m mf ->
  (forall t i a,U t<2 -> U i<U(count(constructorSchema d)m t) -> R m t i a -> R mf t i a) -> (forall t i,hash mf t i=hash m t i) ->
  (forall t i key,KP m t i key -> KP mf t i key) ->
  StoreRelation A D k (constructorSchema d) eq R hash KP m on persistent scratch ->
  StoreRelation A D k (constructorSchema d) eq R hash KP mf on persistent scratch.
Proof.
  intros Frame RF HF KF [[Room Generation] [Open [Persistent [Scratch [Low High]]]]];unfold StoreRelation.
  split; [split; [rewrite (string_frame_sizes _ _ Frame);exact Room|rewrite (string_generation m mf Frame);exact Generation]|].
  split; [rewrite (string_open m mf Frame);exact Open|].
  split; [eapply string_frame_tier;[reflexivity|exact Frame|intros;apply RF;[reflexivity|assumption|assumption]|apply HF|apply KF|exact Persistent]|].
  split; [eapply string_frame_tier;[reflexivity|exact Frame|intros;apply RF;[reflexivity|assumption|assumption]|apply HF|apply KF|exact Scratch]|].
  split;apply string_constructor_layout with (m:=m);assumption.
Qed.
Print Assumptions string_frame_store.
End AguaLFrontStringStoreFrame.
