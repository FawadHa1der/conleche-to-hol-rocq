(** Generic two-tier hash-cons table reset. The persistent probe witnesses
    remain valid, including all occupied probes preceding each found node. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaTable AguaLArenaRelation
  AguaLArenaScratchResetMemory AguaLArenaScratchResetFrame AguaLArenaScratchResetNameControl
  AguaLArenaScratchResetPersistentTables AguaLPendingGraphBoundary AguaLPendingGraphSlots.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaTable AguaLArenaRelation
  AguaLArenaScratchResetMemory AguaLArenaScratchResetFrame AguaLArenaScratchResetNameControl
  AguaLArenaScratchResetPersistentTables AguaLPendingGraphBoundary.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphStore.

Lemma records c m f :
  words (scratchResetMemory m f) (tierA (recordArray (constructorSchema c)) (W 0)) =
  words m (tierA (recordArray (constructorSchema c)) (W 0)).
Proof. apply reset_array; destruct c;discriminate. Qed.
Lemma slots c m f :
  words (scratchResetMemory m f) (tierA (slotArray (constructorSchema c)) (W 0)) =
  words m (tierA (slotArray (constructorSchema c)) (W 0)).
Proof. apply reset_array; destruct c;discriminate. Qed.

Local Opaque scratchResetMemory constructorSchema U W.
Lemma field_read c m f i j :
  field (constructorSchema c) (scratchResetMemory m f) (W 0) i j =
  field (constructorSchema c) m (W 0) i j.
Proof. unfold field,readWord. rewrite records. reflexivity. Qed.
Lemma slot_count c m f :
  slotCount (slotArray (constructorSchema c)) (scratchResetMemory m f) (W 0) =
  slotCount (slotArray (constructorSchema c)) m (W 0).
Proof. unfold slotCount,readWord. rewrite slots. reflexivity. Qed.
Lemma slot_value c m f j :
  slotValue (constructorSchema c) (scratchResetMemory m f) (W 0) j =
  slotValue (constructorSchema c) m (W 0) j.
Proof.
  unfold slotValue. rewrite !scratch_slot_base_zero.
  unfold slotAddress,slotStart,slotOffset,readWord. rewrite !slots. reflexivity.
Qed.
Lemma slot_key c m f j :
  slotKey (constructorSchema c) (scratchResetMemory m f) (W 0) j =
  slotKey (constructorSchema c) m (W 0) j.
Proof. unfold slotKey,slotAddress,slotStart,slotOffset,readWord. rewrite !slots. reflexivity. Qed.
Lemma layout c m f :
  TierLayout (constructorSchema c) m (W 0) ->
  TierLayout (constructorSchema c) (scratchResetMemory m f) (W 0).
Proof. unfold TierLayout,slotCount,slotOffset,readWord. rewrite !slots. trivial. Qed.

Local Opaque count slotValue slotKey slotCount.
Lemma persistent A D k c eq (R : mem -> word -> word -> A -> Prop)
    (hash : mem -> word -> word -> word) (key : mem -> word -> word -> word -> Prop) m f tb :
  (forall i a, R m (W 0) i a -> R (scratchResetMemory m f) (W 0) i a) ->
  (forall i, hash (scratchResetMemory m f) (W 0) i = hash m (W 0) i) ->
  (forall i q, key m (W 0) i q -> key (scratchResetMemory m f) (W 0) i q) ->
  TierRelation A D k (constructorSchema c) eq R hash key m (W 0) tb ->
  TierRelation A D k (constructorSchema c) eq R hash key (scratchResetMemory m f) (W 0) tb.
Proof.
  intros RecordPost Hash Key
    [Count [Cap [Room [Records [Find [Back [Bound [Keys Probe]]]]]]]].
  unfold TierRelation,SlotsOK. rewrite reset_count,records,slot_count.
  split; [exact Count|]. split; [exact Cap|]. split; [exact Room|].
  split; [intros i a At;apply RecordPost; exact (Records i a At)|].
  split; [exact Find|]. split; [exact Back|]. split.
  - intros j J. rewrite slot_value. exact (Bound j J).
  - split.
    + intros j J. rewrite slot_value,slot_key. intro Nonzero. apply Key. exact (Keys j J Nonzero).
    + intros i I. destruct (Probe i I) as [d [Found Prior]]. exists d.
      rewrite Hash. split; [rewrite slot_value; exact Found|].
      intros e E. rewrite slot_value. exact (Prior e E).
Qed.

Theorem reset A D k c eq (R : mem -> word -> word -> A -> Prop)
    (hash : mem -> word -> word -> word) (key : mem -> word -> word -> word -> Prop)
    m on p s f :
  StoreRelation A D k (constructorSchema c) eq R hash key m on p s ->
  bound (W 62) (words m (tier0 1)) = true ->
  (forall i a, R m (W 0) i a -> R (scratchResetMemory m f) (W 0) i a) ->
  (forall i, hash (scratchResetMemory m f) (W 0) i = hash m (W 0) i) ->
  (forall i q, key m (W 0) i q -> key (scratchResetMemory m f) (W 0) i q) ->
  StoreRelation A D k (constructorSchema c) eq R hash key (scratchResetMemory m f)
    (negb (X64Words.eqb f (W 0))) p (empty A (handle k) D).
Proof.
  intros [[Room _] [_ [P [S [Low High]]]]] Ctl Records Hash Key.
  split; [split|].
  - rewrite (proj1 (scratch_reset_frame m f)). exact Room.
  - apply scratch_reset_epoch_bound. exact Ctl.
  - split; [rewrite flag by exact Ctl;reflexivity|]. split.
    + exact (persistent _ _ _ _ _ _ _ _ _ _ _ Records Hash Key P).
    + split.
      * apply tier_relation_empty.
        -- exact (reset_empty _ _ _ Ctl).
        -- exact (AguaLPendingGraphSlots.cleared c m f _ _ _ _ _ _ _ _ S High Ctl).
      * exact (conj (layout c m f Low) (AguaLPendingGraphSlots.layout c m f High)).
Qed.
End AguaLPendingGraphStore.
Print Assumptions AguaLPendingGraphStore.reset.
