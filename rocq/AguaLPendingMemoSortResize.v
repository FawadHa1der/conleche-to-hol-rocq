(** Nonzero resize counts keep the newly published header out of the
    zero-second-key class. The old region remains covered. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLFrontIdGet AguaLArenaMemoLayout AguaLPendingWorkerGraphEffects
  AguaLPendingMemoSortHits AguaLPendingMemoSortRows AguaLPendingMemoSortProgram
  AguaLPendingMemoSortRehash AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLFrontIdGet AguaLArenaMemoLayout AguaLPendingWorkerGraphEffects
  AguaLPendingMemoSortRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoSortResize.
Local Notation P := AguaCheckerSourceProgram.
Module B := AguaLPendingMemoSortProgram.
Module R := AguaLPendingMemoSortRehash.
Local Opaque AguaCheckerSourceProgram W U add mul ld64 run exec invoke set64 X64Words.eqb.

Lemma unchanged k e s t : B.runs k (St64 1 (Const (W 57)) e) s t ->
  locals t = locals s /\ words (heap t) (tier0 53) = words (heap s) (tier0 53).
Proof.
  intro Run. destruct (B.store _ _ _ _ _ _ Run) as (j & v & _ & _ & _ & Eq). subst t.
  split;reflexivity.
Qed.
Lemma transport source epoch m t :
  Rows source epoch m -> words t (tier0 53) = words m (tier0 53) -> Rows source epoch t.
Proof.
  intros Before Same i. unfold cell,readWord. rewrite Same. exact (Before i).
Qed.
Lemma publish source k s t :
  B.runs k B.publish s t -> R.Ready source s -> locals s 8 <> W 0 -> R.Stable source s t.
Proof.
  intros Run Before Positive. unfold B.publish in Run.
  destruct (B.seq _ _ _ _ _ Run) as (u & W0 & Next0).
  destruct (R.write _ _ _ _ _ (W 0) 0 (locals s 6) W0
    ltac:(rewrite header by lia;reflexivity) eq_refl) as [U0 First].
  destruct (B.seq _ _ _ _ _ Next0) as (v & W1 & Next1).
  destruct (R.write _ _ _ _ _ (W 0) 1 (locals u 7) W1
    ltac:(rewrite header by lia;reflexivity) eq_refl) as [U1 Second].
  destruct (B.seq _ _ _ _ _ Next1) as (w & W2 & Next2).
  destruct (R.write _ _ _ _ _ (W 0) 2 (locals v 8) W2
    ltac:(rewrite header by lia;reflexivity) eq_refl) as [U2 Third].
  rewrite U1,U0 in Third.
  assert (Fields : Rows source (locals s 6) (heap w)).
  { refine (AguaLPendingMemoSortRows.publish _ _ _ _ (W 0) (locals u 7) _ Before _ Positive).
    exists (heap u),(heap v). exact (conj First (conj Second Third)). }
  destruct (B.seq _ _ _ _ _ Next2) as (c & Control & Next3).
  destruct (unchanged _ _ _ _ Control) as [Loc Mem].
  destruct (B.seq _ _ _ _ _ Next3) as (a & A & Next4).
  destruct (B.assign _ _ _ _ _ A) as (x & _ & Eq). subst a.
  destruct (B.seq _ _ _ _ _ Next4) as (b & D & Search).
  destruct (B.assign _ _ _ _ _ D) as (y & _ & Eq). subst b.
  destruct (B.search _ _ _ Search) as [Same Keep].
  assert (K : R.Kept s t).
  { unfold R.Kept. rewrite (Keep 6%nat eq_refl),(Keep 8%nat eq_refl),(Keep 2%nat eq_refl).
    cbn [setLoc locals Nat.eqb]. rewrite Loc,U2,U1,U0. repeat split. }
  split;[exact K|]. unfold R.Ready. rewrite (proj1 K).
  refine (transport _ _ _ (heap t) Fields _). rewrite Same. exact Mem.
Qed.

Lemma reserve source k s t :
  B.runs k B.reserve s t -> R.Ready source s ->
  R.Ready source t /\ locals t 6 = locals s 6 /\ locals t 2 = locals s 2.
Proof.
  intros Run Before. unfold B.reserve in Run.
  destruct (B.choose _ _ _ _ _ Run) as [[_ Grow]|[_ Eq]];[|subst t;auto].
  unfold B.resize in Grow.
  destruct (B.seq _ _ _ _ _ Grow) as (a & A & N0).
  destruct (B.assign _ _ _ _ _ A) as (x & _ & Eq). subst a.
  destruct (B.seq _ _ _ _ _ N0) as (b & D & N1).
  destruct (B.assign _ _ _ _ _ D) as (y & _ & Eq). subst b.
  destruct (B.seq _ _ _ _ _ N1) as (c & E & N2).
  destruct (B.assign _ _ _ _ _ E) as (n & _ & Eq). subst c.
  destruct (B.seq _ _ _ _ _ N2) as (d & Nonempty & N3).
  destruct (B.guard _ _ _ _ _ Nonempty) as [Nonzero Eq]. subst d.
  change (Ok (X64Words.eqb n (W 0)) = Ok false) in Nonzero. injection Nonzero as Ne.
  apply X64Words.eqb_false in Ne.
  destruct (B.seq _ _ _ _ _ N3) as (e & Bounds & N4).
  destruct (B.guard _ _ _ _ _ Bounds) as [_ Eq]. subst e.
  destruct (B.seq _ _ _ _ _ N4) as (f & Reset & N5).
  destruct (B.assign _ _ _ _ _ Reset) as (z & _ & Eq). subst f.
  destruct (B.seq _ _ _ _ _ N5) as (u & Move & Publish).
  destruct (R.move source _ _ _ Move Before) as [(Epoch & Count & Kept) Middle].
  assert (Large : locals u 8 <> W 0) by (rewrite Count;exact Ne).
  destruct (publish _ _ _ _ Publish Middle Large) as [(Final & _ & Value) End].
  exact (conj End (conj (eq_trans Final Epoch) (eq_trans Value Kept))).
Qed.
End AguaLPendingMemoSortResize.
Print Assumptions AguaLPendingMemoSortResize.reserve.
