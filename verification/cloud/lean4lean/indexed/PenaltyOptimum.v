(** Exact adaptive costs on one public penalty. An exact syntactic
    depth promise and an upper bound give the same optimal budgets. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum HiddenModel HiddenCount HiddenSolve SharedCNF ZeroFace SparseGate
  SparseQueries SparseLast SparseLastCost SparseCap SparseUpper SparseRank.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import PenaltyRay PenaltyUpper PenaltyHeight PenaltyDelay PenaltyLower.

Definition exact_depth d D n (t:machine n) :=
  forall v, vlevel_wf (arity d) v -> depth v = D ->
    (run t v = true <-> collapsed (world_at d v)).
Definition pad d D v := VLMax v (VLIMax (lift_input d D) VLZero).

Lemma pad_eval d D v xs : val xs (pad d D v) = val xs v.
Proof. unfold pad. cbn [vlevel_eval vlevel_imax_nat]. apply Nat.max_0_r. Qed.

Lemma pad_run d D n (t:machine n) v : run t (pad d D v) = run t v.
Proof.
  induction t as [b|n xs f ih];[reflexivity|]. cbn [run]. rewrite pad_eval. apply ih.
Qed.

Theorem padding d D n (t:machine n) : exact_depth d D t <-> bounded d D t.
Proof.
  split;[|intros ok v wf dep;apply ok;auto;lia].
  intros ok v wf dep. destruct (lifted d D) as [formed [eq _]].
  assert (wp : vlevel_wf (arity d) (pad d D v)) by exact (conj wf (conj formed I)).
  assert (dp : depth (pad d D v) = D)
    by (unfold pad;cbn [depth];rewrite eq;lia).
  rewrite <- (pad_run d D t v), (ok _ wp dp), (PenaltyRay.ray wp),(PenaltyRay.ray wf).
  unfold carries. setoid_rewrite pad_eval. reflexivity.
Qed.

Theorem known_positive d D n h : 0 < d -> 0 < D ->
  ((exists t:machine n, limited h t /\ bounded d D t) <->
      2^d+1 <= n /\ D+2 <= h).
Proof.
  intros big dep. split.
  - intros [t [cap ok]]. split.
    + apply (@SparseLastCost.lower d collapsed n t big (or_intror eq_refl)).
      intros v wf depth_one. apply ok;auto;lia.
    + destruct (@formation d D big) as [wf [df [wp dp]]].
      destruct (@separate_floor d D n t big (ok _ wf ltac:(lia)) (ok _ wp ltac:(lia)))
        as [xs [m hi]]. pose proof (asks cap m 0). lia.
  - intros [le hi]. rewrite <-SparseQueries.count,Nat.add_1_r in le.
    induction le as [|n le ih].
    + exists (test d (S D)). split;[eapply weaken;[|exact (test_limit d (S D))];lia|apply known].
    + destruct ih as [t [a b]]. exists (query [] (fun _ => t)).
      split;[split;[constructor|auto]|exact b].
Qed.

Theorem known_zero d n h :
  ((exists t:machine n, limited h t /\ bounded d 0 t) <-> 1 <= n /\ 1 <= h).
Proof.
  split.
  - intros [t [cap ok]]. destruct (separate_zero ok) as [xs [m hi]].
    pose proof (asks cap m 0). split;[|lia].
    rewrite <- (HiddenCount.size t VLZero).
    destruct (transcript t VLZero);[contradiction|cbn;lia].
  - intros [le hi]. induction le as [|n le ih].
    + exists bare. split;[split;[constructor;[exact hi|constructor]|intros;exact I]|apply zero_depth].
    + destruct ih as [t [a b]]. exists (query [] (fun _ => t)).
      split;[split;[constructor|auto]|exact b].
Qed.

Theorem unknown_depth d n H : 0 < d ->
  ((exists t:machine n, ceiling_on d H t /\ uniform d t) <->
      2^d+2 <= n /\ forall c, S c <= H c).
Proof.
  intro big. split.
  - intros [t [cap ok]]. exact (conj (extra big ok) (pointwise big ok cap)).
  - intros [le hi]. rewrite <-SparseQueries.count in le.
    replace (length (words d)+2) with (S (S (length (words d)))) in le by lia.
    induction le as [|n le ih].
    + exists (calibrate d). split;[|apply unknown].
      intros v wf xs m i. exact (Nat.le_trans _ _ _ (@actual d v wf xs m i) (hi _)).
    + destruct ih as [t [a b]]. exists (query [] (fun _ => t)). split;[|exact b].
      intros v wf xs [<-|m] i;[destruct i;cbn;lia|exact (a v wf xs m i)].
Qed.

Corollary no_fixed_height d n h (t:machine n) : 0 < d -> uniform d t -> ~limited h t.
Proof.
  intros big ok cap. assert (on : ceiling_on d (fun _ => h) t).
  { intros v wf xs m. exact (asks cap m). }
  pose proof (pointwise big ok on h). lia.
Qed.

Print Assumptions pad_eval.
Print Assumptions pad_run.
Print Assumptions padding.
Print Assumptions known_positive.
Print Assumptions known_zero.
Print Assumptions unknown_depth.
Print Assumptions no_fixed_height.
