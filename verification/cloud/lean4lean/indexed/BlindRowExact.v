(** Exact minimax counts for one hidden input. Both lower bounds
    use the same fixed, imax-free public output 1 + max x_i. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace ZeroFaceBlock.
From Joint Require Import ZeroFaceLive.
From Joint Require Import ZeroFaceTotal.
From Joint Require Import ZeroFaceExamples.
From Joint Require Import AxisPrefix.
From Joint Require Import AxisPrefixRow AxisPrefixOrigin AxisPrefixSpectrum
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenBoard HiddenSolve UnaryBlind.
From Joint Require Import BlindRow BlindRowBlock BlindRowMachine HiddenLower HiddenWitness
  BlindRowHard.

Fixpoint reverse n (t:machine n) : machine n :=
  match t with
  | stop b => stop (negb b)
  | query xs next => query xs (fun r => reverse (next r))
  end.
Lemma flip n (t:machine n) u : run (reverse t) u = negb (run t u).
Proof. induction t;[reflexivity|cbn;auto]. Qed.

Theorem rank_lower k n (t:machine n) :
  (forall u, vlevel_wf (S k) u -> depth u <= 1 ->
    (run t u = true <-> at_number (env k u (target (S k))) 2)) -> S (S k) <= n.
Proof.
  intro ok. set (U := S k).
  assert (scope : forall i, In i (seq 0 U) -> i < U) by (intros i m;apply in_seq in m;lia).
  assert (base : run (reverse t) (hard U) = true).
  { destruct (scopes U 0) as (_ & _ & w & d & _).
    rewrite flip,negb_true_iff. apply not_true_is_false. rewrite (ok _ w ltac:(lia)).
    exact (@hard_misses k). }
  assert (alt : forall i, In i (seq 0 U) -> run (reverse t) (low U i) = false).
  { intros i m. destruct (scopes U i) as (_ & _ & _ & _ & w & d & _).
    rewrite flip,negb_false_iff. apply (proj2 (ok _ w ltac:(lia))). exact (low_hits (scope i m)). }
  destruct (@tight U (hard U) (high U) (low U) (@off U) (@axes U) n (reverse t) _
    (seq_NoDup U 0) scope base alt) as [le clash].
  rewrite length_seq in le,clash. destruct (Nat.eq_dec U n) as [eq|ne];[|unfold U in *;lia].
  destruct (clash eq ltac:(unfold U in *;lia)) as [i [_ miss]].
  destruct (scopes U i) as (_ & _ & _ & _ & _ & _ & w & d).
  rewrite flip,negb_false_iff in miss. exfalso. apply (@high_misses k i).
  exact (proj1 (ok _ w ltac:(lia)) miss).
Qed.

Lemma axis_test k u : vlevel_wf (S k) u ->
  (collapsed (env k u (target (S k))) <-> exists i, i < S k /\ val (ray i 1) u = 0).
Proof.
  intro wu. destruct (scopes (S k) 0) as (w & p & _).
  rewrite <- (@sufficient_total k _ w p u wu).
  unfold collapse_probe. rewrite visit_run,existsb_exists. unfold digits. split.
  - intros [i [m hit]]. apply in_seq in m. unfold BlindRow.passes in hit.
    rewrite andb_true_iff,Nat.leb_le in hit. exists i. lia.
  - intros [i [m z]]. exists i. split;[apply in_seq;lia|].
    unfold BlindRow.passes. rewrite z,active_live,andb_true_iff. split;[|reflexivity].
    apply live_exact. intro xs. unfold target. cbn [vlevel_eval].
    pose proof (@collect_lower (seq 0 (S k)) xs i ltac:(apply in_seq;lia)). unfold full. lia.
Qed.

Lemma controlled U i : i < U -> vlevel_wf U (mask U i) /\ depth (mask U i) = 0.
Proof.
  intro h. destruct (@collect_scope U (others U i) ltac:(intros j m;apply others_spec in m;tauto))
    as [a [b _]]. fold (omit U i) in a,b. unfold mask. cbn [vlevel_wf depth].
  rewrite b. tauto.
Qed.

Lemma difference U i xs : i < U -> val xs (mask U i) <> val xs (full U) -> single U i xs.
Proof.
  intro lt. rewrite (@full_split U i xs lt). unfold mask. cbn [vlevel_eval].
  unfold vlevel_imax_nat. destruct (val xs (omit U i)) eqn:o;[|tauto].
  intro ne. split;[lia|exact (proj1 (omit_zero U i xs) o)].
Qed.

Theorem total_lower k n (t:machine n) :
  (forall u, vlevel_wf (S k) u -> depth u = 0 ->
    (run t u = true <-> collapsed (env k u (target (S k))))) -> S k <= n.
Proof.
  intro ok. set (U := S k).
  refine (@count (full U) (mask U) U _ n t _).
  - intros i j xs a b x y.
    exact (unique a (@difference U i xs a x) (@difference U j xs b y)).
  - intros i m. destruct (formed U) as [w [d _]]. destruct (controlled m) as [wf dep].
    assert (yes : run t (mask U i) = true).
    { rewrite (ok _ wf dep),(axis_test wf). exists i. split;[assumption|].
      assert (z : val (ray i 1) (omit U i) = 0).
      { apply omit_zero. intros j _ ne. rewrite ray_at. destruct (Nat.eqb_spec j i);congruence. }
      unfold mask. cbn [vlevel_eval]. now rewrite z. }
    rewrite yes. intros eq. symmetry in eq. rewrite (ok _ w d),(axis_test w) in eq.
    destruct eq as [j [lt z]].
    pose proof (@collect_lower (seq 0 (S k)) (ray j 1) j ltac:(apply in_seq;lia)) as big.
    rewrite ray_at,Nat.eqb_refl in big. unfold U,full in z. lia.
Qed.

Theorem exact_rank k :
  (forall v r, vlevel_wf (S k) v -> peaks (S k) v ->
    exists t:machine (S (S k)), ranking k v t r) /\
  (forall n (t:machine n), ranking k (target (S k)) t 2 -> S (S k) <= n).
Proof.
  split.
  - intros v r wf p. rewrite <- (budget k).
    exists (rank_probe k v r). exact (@sufficient_rank k v r wf p).
  - intros n t ok. apply (@rank_lower k n t). intros u w _. exact (ok u w).
Qed.

Theorem exact_total k :
  (forall v, vlevel_wf (S k) v -> peaks (S k) v ->
    exists t:machine (S k), collapse k v t) /\
  (forall n (t:machine n), collapse k (target (S k)) t -> S k <= n).
Proof.
  split.
  - intros v wf p. rewrite <- (budget k).
    exists (collapse_probe k v). exact (@sufficient_total k v wf p).
  - intros n t ok. apply (@total_lower k n t). intros u w _. exact (ok u w).
Qed.

Print Assumptions flip.
Print Assumptions rank_lower.
Print Assumptions axis_test.
Print Assumptions controlled.
Print Assumptions difference.
Print Assumptions total_lower.
Print Assumptions exact_rank.
Print Assumptions exact_total.
