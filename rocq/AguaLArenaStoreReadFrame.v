(** Complete store preservation observes only the control cells actually
    read by that store. Unrelated front-end ID counters may therefore change. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots
  AguaLArenaTable AguaLArenaRelation.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots AguaLArenaTable AguaLArenaRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStoreReadFrame.
Record StoreReadFrame schema m mf : Prop := {
  read_frame_control_size : List.length (words mf (tier0 1))=List.length (words m (tier0 1));
  read_frame_generation : readWord mf (tier0 1) (W 62)=readWord m (tier0 1) (W 62);
  read_frame_open : readWord mf (tier0 1) (W 1)=readWord m (tier0 1) (W 1);
  read_frame_count : forall t,U t<2 -> count schema mf t=count schema m t;
  read_frame_arrays : forall t,words mf (tierA (recordArray schema) t)=words m (tierA (recordArray schema) t) /\
    words mf (tierA (slotArray schema) t)=words m (tierA (slotArray schema) t)
}.
Local Opaque U W add mul sub.
Theorem read_framed_field schema m mf t i f : StoreReadFrame schema m mf -> field schema mf t i f=field schema m t i f.
Proof. intro Frame; unfold field,readWord; now rewrite (proj1 (read_frame_arrays _ _ _ Frame t)). Qed.
Theorem read_framed_slot_count schema m mf t : StoreReadFrame schema m mf ->
  slotCount (slotArray schema) mf t=slotCount (slotArray schema) m t.
Proof. intro Frame; unfold slotCount,readWord; now rewrite (proj2 (read_frame_arrays _ _ _ Frame t)). Qed.
Theorem read_framed_slot schema m mf t j : StoreReadFrame schema m mf ->
  slotValue schema mf t j=slotValue schema m t j /\ slotKey schema mf t j=slotKey schema m t j.
Proof.
  intro Frame; unfold slotValue,slotKey,slotAddress,slotStart,slotOffset,slotBase.
  rewrite (read_frame_generation _ _ _ Frame); unfold readWord;
    rewrite (proj2 (read_frame_arrays _ _ _ Frame t)); split; reflexivity.
Qed.
Theorem read_framed_layout schema m mf t : StoreReadFrame schema m mf -> TierLayout schema m t -> TierLayout schema mf t.
Proof.
  intros Frame Layout; unfold TierLayout,slotCount,slotOffset,readWord in *;
    rewrite (proj2 (read_frame_arrays _ _ _ Frame t)); exact Layout.
Qed.
Theorem read_framed_tier A D kind schema eq R hash KP m mf t tb : U t<2 -> StoreReadFrame schema m mf ->
  (forall i a,R m t i a -> R mf t i a) ->
  (forall i,hash mf t i=hash m t i) -> (forall i key,KP m t i key -> KP mf t i key) ->
  TierRelation A D kind schema eq R hash KP m t tb -> TierRelation A D kind schema eq R hash KP mf t tb.
Proof.
  intros Tier Obs RecordsPost Hash KeysPost [Count [Cap [Room [Records [Forward [Back [Bounds [Keys Reach]]]]]]]].
  unfold TierRelation; rewrite (read_frame_count schema m mf Obs t Tier),(proj1 (read_frame_arrays schema m mf Obs t)).
  split; [exact Count|split; [exact Cap|split; [exact Room|split]]].
  - intros i a At; apply RecordsPost,Records; exact At.
  - split; [exact Forward|split; [exact Back|]].
    unfold SlotsOK; rewrite (read_framed_slot_count schema m mf t Obs); split.
    + intros j J; rewrite (proj1 (read_framed_slot schema m mf t j Obs)); exact (Bounds j J).
    + split.
      * intros j J Live; rewrite (proj1 (read_framed_slot schema m mf t j Obs)) in Live|-*.
        rewrite (proj2 (read_framed_slot schema m mf t j Obs)); apply KeysPost,Keys; assumption.
      * intros i I; rewrite Hash; destruct (Reach i I) as [d [At Path]]; exists d; split.
        -- rewrite (proj1 (read_framed_slot schema m mf t _ Obs)); exact At.
        -- intros e E; rewrite (proj1 (read_framed_slot schema m mf t _ Obs)); exact (Path e E).
Qed.
Theorem read_framed_store A D kind schema eq R hash KP m mf on persistent scratch : StoreReadFrame schema m mf ->
  (forall t i a,R m t i a -> R mf t i a) ->
  (forall t i,hash mf t i=hash m t i) -> (forall t i key,KP m t i key -> KP mf t i key) ->
  StoreRelation A D kind schema eq R hash KP m on persistent scratch ->
  StoreRelation A D kind schema eq R hash KP mf on persistent scratch.
Proof.
  intros Obs Records Hash Keys [[Room Base] [Open [Persistent [Scratch [Low High]]]]].
  unfold StoreRelation; rewrite (read_frame_control_size _ _ _ Obs),
    (read_frame_generation _ _ _ Obs),(read_frame_open _ _ _ Obs).
  split; [exact (conj Room Base)|split; [exact Open|split]].
  - exact (read_framed_tier A D kind schema eq R hash KP m mf (W 0) persistent eq_refl Obs (Records _) (Hash _) (Keys _) Persistent).
  - split; [exact (read_framed_tier A D kind schema eq R hash KP m mf (W 1) scratch eq_refl Obs (Records _) (Hash _) (Keys _) Scratch)|].
    split; exact (read_framed_layout schema m mf _ Obs Low) || exact (read_framed_layout schema m mf _ Obs High).
Qed.
Print Assumptions read_framed_store.
End AguaLArenaStoreReadFrame.
