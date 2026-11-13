(** Full nonempty store preservation from a concrete constructor footprint
    and proved local record/hash/key observations. No lookup invariant is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProtectedMemory
  AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProtectedMemory AguaLArenaProtectedObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaProtectedStore.
Local Opaque U W.
Theorem protected_tier A D k c d eq R hash KP m mf t tb : c<>d -> U t<2 -> ConstructorFrame c m mf ->
  (forall i a,R m t i a -> R mf t i a) -> (forall i,hash mf t i=hash m t i) ->
  (forall i key,KP m t i key -> KP mf t i key) ->
  TierRelation A D k (constructorSchema d) eq R hash KP m t tb ->
  TierRelation A D k (constructorSchema d) eq R hash KP mf t tb.
Proof.
  intros Different T Frame RecordsFrame HashFrame KeysFrame
    [Count [Cap [Room [Records [Forward [Back [Bounds [Keys Reach]]]]]]]].
  assert (Slots:slotCount (slotArray (constructorSchema d)) mf t=slotCount (slotArray (constructorSchema d)) m t).
  { unfold slotCount,readWord; rewrite (proj2 (protected_constructor_arrays c d m mf t Different Frame)); reflexivity. }
  unfold TierRelation; rewrite (protected_constructor_count c d m mf t Different T Frame),
    (frame_sizes _ _ _ _ _ Frame); split; [exact Count|]; split; [exact Cap|]; split; [exact Room|].
  split; [intros i a At;apply RecordsFrame;apply Records;exact At|].
  split; [exact Forward|]; split; [exact Back|].
  unfold SlotsOK; rewrite Slots; split.
  - intros j J; rewrite (proj1 (protected_constructor_slot c d m mf t j Different Frame));apply Bounds;exact J.
  - split.
    + intros j J Nonzero; rewrite (proj1 (protected_constructor_slot c d m mf t j Different Frame)) in Nonzero|-*.
      rewrite (proj2 (protected_constructor_slot c d m mf t j Different Frame));apply KeysFrame;apply Keys;assumption.
    + intros i I; rewrite HashFrame; destruct (Reach i I) as [distance [At Before]].
      exists distance; split.
      * rewrite (proj1 (protected_constructor_slot c d m mf t _ Different Frame));exact At.
      * intros e E; rewrite (proj1 (protected_constructor_slot c d m mf t _ Different Frame));apply Before;exact E.
Qed.
Theorem protected_store A D k c d eq R hash KP m mf on persistent scratch : c<>d -> ConstructorFrame c m mf ->
  (forall t i a,R m t i a -> R mf t i a) -> (forall t i,hash mf t i=hash m t i) ->
  (forall t i key,KP m t i key -> KP mf t i key) ->
  StoreRelation A D k (constructorSchema d) eq R hash KP m on persistent scratch ->
  StoreRelation A D k (constructorSchema d) eq R hash KP mf on persistent scratch.
Proof.
  intros Different Frame RF HF KF [[Room Generation] [Open [Persistent [Scratch [Low High]]]]];unfold StoreRelation.
  split; [split; [rewrite (frame_sizes _ _ _ _ _ Frame);exact Room|rewrite (protected_generation c m mf Frame);exact Generation]|].
  split; [rewrite (protected_open c m mf Frame);exact Open|].
  split; [eapply protected_tier;[exact Different|reflexivity|exact Frame|apply RF|apply HF|apply KF|exact Persistent]|].
  split; [eapply protected_tier;[exact Different|reflexivity|exact Frame|apply RF|apply HF|apply KF|exact Scratch]|].
  split;apply protected_constructor_layout with (c:=c) (m:=m);assumption.
Qed.
Print Assumptions protected_store.
End AguaLArenaProtectedStore.
