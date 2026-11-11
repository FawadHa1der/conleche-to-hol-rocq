(** Read-based store observations, used to preserve a table across writes to
    separate derived columns. No final store relation is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots
  AguaLArenaTable AguaLArenaRelation.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots AguaLArenaTable AguaLArenaRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStoreObservation.
Definition StoreObservation schema m mf := words mf (tier0 1)=words m (tier0 1) /\
  forall t,words mf (tierA (recordArray schema) t)=words m (tierA (recordArray schema) t) /\
    words mf (tierA (slotArray schema) t)=words m (tierA (slotArray schema) t).
Local Opaque U W add mul sub.
Theorem observed_control schema m mf i : StoreObservation schema m mf ->
  readWord mf (tier0 1) i=readWord m (tier0 1) i.
Proof. intros [Control Arrays]; unfold readWord; now rewrite Control. Qed.
Theorem observed_count schema m mf t : StoreObservation schema m mf -> count schema mf t=count schema m t.
Proof. intro Obs; unfold count; exact (observed_control schema m mf _ Obs). Qed.
Theorem observed_field schema m mf t i f : StoreObservation schema m mf -> field schema mf t i f=field schema m t i f.
Proof. intros [Control Arrays]; unfold field,readWord; now rewrite (proj1 (Arrays t)). Qed.
Theorem observed_slot_count schema m mf t : StoreObservation schema m mf ->
  slotCount (slotArray schema) mf t=slotCount (slotArray schema) m t.
Proof. intros [Control Arrays]; unfold slotCount,readWord; now rewrite (proj2 (Arrays t)). Qed.
Theorem observed_slot schema m mf t j : StoreObservation schema m mf ->
  slotValue schema mf t j=slotValue schema m t j /\ slotKey schema mf t j=slotKey schema m t j.
Proof.
  intros [Control Arrays]; unfold slotValue,slotKey,slotAddress,slotStart,slotOffset,slotBase,readWord;
    rewrite Control,(proj2 (Arrays t)); split; reflexivity.
Qed.
Theorem observed_layout schema m mf t : StoreObservation schema m mf -> TierLayout schema m t -> TierLayout schema mf t.
Proof.
  intros [Control Arrays] Layout; unfold TierLayout,slotCount,slotOffset,readWord in *;
    rewrite (proj2 (Arrays t)); exact Layout.
Qed.
Theorem observed_tier A D kind schema eq R hash KP m mf t tb : StoreObservation schema m mf ->
  (forall i a,R m t i a -> R mf t i a) ->
  (forall i,hash mf t i=hash m t i) -> (forall i key,KP m t i key -> KP mf t i key) ->
  TierRelation A D kind schema eq R hash KP m t tb -> TierRelation A D kind schema eq R hash KP mf t tb.
Proof.
  intros Obs RecordsPost Hash KeysPost [Count [Cap [Room [Records [Forward [Back [Bounds [Keys Reach]]]]]]]].
  unfold TierRelation; rewrite (observed_count schema m mf t Obs),(proj1 (proj2 Obs t)).
  split; [exact Count|split; [exact Cap|split; [exact Room|split]]].
  - intros i a At; apply RecordsPost,Records; exact At.
  - split; [exact Forward|split; [exact Back|]].
    unfold SlotsOK; rewrite (observed_slot_count schema m mf t Obs); split.
    + intros j J; rewrite (proj1 (observed_slot schema m mf t j Obs)); exact (Bounds j J).
    + split.
      * intros j J Live; rewrite (proj1 (observed_slot schema m mf t j Obs)) in Live|-*.
        rewrite (proj2 (observed_slot schema m mf t j Obs)); apply KeysPost,Keys; assumption.
      * intros i I; rewrite Hash; destruct (Reach i I) as [d [At Path]]; exists d; split.
        -- rewrite (proj1 (observed_slot schema m mf t _ Obs)); exact At.
        -- intros e E; rewrite (proj1 (observed_slot schema m mf t _ Obs)); exact (Path e E).
Qed.
Theorem observed_store A D kind schema eq R hash KP m mf on persistent scratch : StoreObservation schema m mf ->
  (forall t i a,R m t i a -> R mf t i a) ->
  (forall t i,hash mf t i=hash m t i) -> (forall t i key,KP m t i key -> KP mf t i key) ->
  StoreRelation A D kind schema eq R hash KP m on persistent scratch ->
  StoreRelation A D kind schema eq R hash KP mf on persistent scratch.
Proof.
  intros Obs Records Hash Keys [[Room Base] [Open [Persistent [Scratch [Low High]]]]].
  unfold StoreRelation; rewrite (proj1 Obs),!(observed_control schema m mf _ Obs).
  split; [exact (conj Room Base)|split; [exact Open|split]].
  - exact (observed_tier A D kind schema eq R hash KP m mf (W 0) persistent Obs (Records _) (Hash _) (Keys _) Persistent).
  - split; [exact (observed_tier A D kind schema eq R hash KP m mf (W 1) scratch Obs (Records _) (Hash _) (Keys _) Scratch)|].
    split; exact (observed_layout schema m mf _ Obs Low) || exact (observed_layout schema m mf _ Obs High).
Qed.
Print Assumptions observed_store.
End AguaLArenaStoreObservation.
