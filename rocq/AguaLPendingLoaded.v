(** At the phase A handoff the count already has the required bound.
    For a successful phase B traversal every third word exists, so the
    unchecked position slot also exists. Decoding the value groups is
    exactly what remains to reconstruct a unique pending sequence. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap AguaLArenaMemory
  AguaLErecInitializedPool AguaLFrontIdGet AguaLEnvRec AguaLPendingCell
  AguaLPendingDecode AguaLPendingMarker AguaLPendingPhaseB AguaLPendingDriver
  AguaLPendingReads.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLArenaMemory
  AguaLFrontIdGet AguaLEnvRec AguaLPendingCell AguaLPendingDecode
  AguaLPendingPhaseB AguaLPendingDriver AguaLPendingReads.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLoaded.

Lemma empty m : pendCount m = 0 -> PendR m [].
Proof.
  intro Zero. constructor.
  - exact Zero.
  - intros j Inside. inversion Inside.
  - rewrite Zero. unfold pendingLimit. lia.
Qed.

Theorem initial t input pins : PendR (initialHeap t input pins) [].
Proof.
  apply empty. unfold pendCount.
  assert (Header : readWord (initialHeap t input pins) (tier0 1) (W 130) = W 0).
  { unfold readWord. apply AguaLErecInitializedPool.repeat_zero_read. }
  rewrite Header. reflexivity.
Qed.

Theorem loaded t input pins mode value :
  PendR (setGlobal (initialHeap t input pins) mode value) [].
Proof.
  apply empty. exact (@AguaLPendingDecode.count _ _ (initial t input pins)).
Qed.

Local Opaque U W readWord decVG decPend.

Lemma unique_queue m xs ys : PendR m xs -> PendR m ys -> xs = ys.
Proof.
  intros [X RX _] [Y RY _].
  apply (@nth_ext PendingCheck xs ys defaultPending defaultPending).
  - exact (eq_trans (eq_sym X) Y).
  - intros j Inside.
    pose proof (RX j Inside). pose proof (RY j ltac:(lia)). congruence.
Qed.

Definition recordAt m j :=
  match decPend m j with Some pc => pc | None => defaultPending end.
Definition queueOf m n := map (recordAt m) (seq 0 n).

Lemma queue_length m n : List.length (queueOf m n) = n.
Proof. unfold queueOf. rewrite map_length, seq_length. reflexivity. Qed.

Lemma queue_record m n j : j < n ->
  nth j (queueOf m n) defaultPending = recordAt m j.
Proof.
  intro Inside.
  rewrite (@nth_indep PendingCheck (queueOf m n) j defaultPending (recordAt m 0))
    by (rewrite queue_length; exact Inside).
  unfold queueOf. rewrite (@map_nth nat PendingCheck (recordAt m) (seq 0 n) 0 j).
  rewrite seq_nth by exact Inside. reflexivity.
Qed.

Theorem handoff_queue input pins m n :
  Handoff input pins m n ->
  (exists! queue, PendR m queue) <->
  (forall j, j < Z.to_nat (U n) -> exists pc, decPend m j = Some pc).
Proof.
  intros [_ [_ [Load Bound]]].
  assert (Size : pendCount m = Z.to_nat (U n)).
  { unfold pendCount. rewrite (front_id_ld64 m (tier0 1) (W 130) n Load). reflexivity. }
  split.
  - intros (queue & [Count Recs _] & _) j Inside.
    exists (nth j queue defaultPending). apply Recs. lia.
  - intro All.
    assert (Related : PendR m (queueOf m (Z.to_nat (U n)))).
    { constructor.
      - rewrite queue_length. exact Size.
      - intros j Inside. rewrite queue_length in Inside. rewrite queue_record by exact Inside.
        destruct (All j Inside) as [pc Decode].
        unfold recordAt. rewrite Decode. reflexivity.
      - rewrite Size, Z2Nat.id by exact (proj1 (U_range n)). exact Bound. }
    exists (queueOf m (Z.to_nat (U n))). split; [exact Related|].
    intros other Other. exact (unique_queue _ _ _ Related Other).
Qed.

Definition GroupAt m j :=
  exists g group, nth_error (records m) (3*j) = Some g /\
    decVG (erecP m) (Z.to_nat (U g)) = Some group.

Lemma read_decode m j :
  ReadAt m j -> ((exists pc, decPend m j = Some pc) <-> GroupAt m j).
Proof.
  intros (g & v & k & s & values & after & Handle & Visible & _ & _ & _). split.
  - intros [pc Decode].
    destruct (proj1 (decPend_spec _ _ _) Decode) as (q & i & w & Q & _ & _ & VG & _).
    exists q,(vg pc). exact (conj Q VG).
  - intros (q & group & Q & VG). rewrite Handle in Q. injection Q as Same. subst q.
    assert (EndSlot : 3*j+2 < List.length (records m)).
    { apply nth_error_Some. rewrite Visible. discriminate. }
    destruct (nth_error (records m) (3*j+1)) as [i|] eqn:Position.
    + exists (Pending group (Z.to_nat (U i)) (Z.to_nat (U v))).
      apply decPend_spec. exists g,i,v.
      exact (conj Handle (conj Position (conj Visible (conj VG (conj eq_refl eq_refl))))).
    + apply nth_error_None in Position. lia.
Qed.

Theorem handoff_groups input pins m n final :
  Handoff input pins m n -> PendingRun m n final ->
  ((exists! queue, PendR m queue) <->
   (forall j, j < Z.to_nat (U n) -> GroupAt m j)).
Proof.
  intros HandoffA Run. rewrite (handoff_queue _ _ _ _ HandoffA).
  destruct (pending_reads _ _ _ Run) as [_ [_ Reads]].
  split; intros All j Inside.
  - apply (proj1 (read_decode _ _ (Reads j Inside))). exact (All j Inside).
  - apply (proj2 (read_decode _ _ (Reads j Inside))). exact (All j Inside).
Qed.

End AguaLPendingLoaded.
Print Assumptions AguaLPendingLoaded.loaded.
Print Assumptions AguaLPendingLoaded.handoff_groups.
