(** Delay one probe of a numerical solver without creating
    arbitrarily high crossings. A constant is guarded by the public
    input, preserving cut zero and every cut above the constant. *)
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
From Joint Require Import PenaltyRay PenaltyUpper PenaltyDelay PenaltyCut
  PenaltySpectrum PenaltyRank.

Definition all_solver d n (t:machine n) :=
  forall v, vlevel_wf (arity d) v -> (run t v = true <-> numerical (world_at d v)).

Lemma sufficient d v b : vlevel_wf (arity d) v -> val (ones d) v <= b ->
  (numerical (world_at d v) <-> at_number (world_at d v) (S b)).
Proof.
  intros wf big. rewrite (all_ranks wf),(spectrum _ wf). intuition lia.
Qed.

Lemma threshold d v b : vlevel_wf (arity d) v -> 0 < b -> depth v <= b ->
  (numerical (world_at d v) <-> at_number (world_at d v) (S b)).
Proof.
  intros wf pos dep. pose proof (installation wf) as ok.
  unfold world_at. rewrite (numerical_iff ok),(all_spec ok),(rank_exact ok).
  split;[auto|]. intros up k. destruct (le_lt_dec k b);[apply up;lia|].
  destruct (up b (le_n _)) as (n & y & xs & [eq|[]] & hit). injection eq as <- <-.
  exists nameF,v,(map (raise (k-b)) xs). split;[now left|].
  replace k with (b+(k-b)) at 1 by lia. exact (@leap_raise (input d) v b xs (k-b) dep hit).
Qed.

Definition mask d D := VLIMax (strat_numeral D) (input d).
Definition over d D v := VLMax v (mask d D).

Lemma scope d D v : vlevel_wf (arity d) v -> vlevel_wf (arity d) (over d D v).
Proof.
  intro wf. exact (conj wf (conj (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf D))
                                      (input_wf d))).
Qed.

Lemma value d D xs : val xs (mask d D) =
    if val xs (input d) =? 0 then 0 else Nat.max D (val xs (input d)).
Proof.
  unfold mask. cbn [vlevel_eval]. rewrite strat_numeral_eval.
  unfold vlevel_imax_nat. destruct (val xs (input d));reflexivity.
Qed.

Lemma same_cut d D v b : D <= b ->
  (crosses (fun _ => input d) [(nameF,over d D v)] b <->
   crosses (fun _ => input d) [(nameF,v)] b).
Proof.
  intro bound. split;intros (n & y & xs & [eq|[]] & lo & hi);injection eq as <- <-.
  - exists nameF,v,xs. split;[now left|]. unfold over in hi. cbn [vlevel_eval] in hi.
    rewrite value in hi. unfold leap. destruct (_ =? _) in hi;lia.
  - exists nameF,(over d D v),xs. split;[now left|]. unfold leap,over. cbn [vlevel_eval]. lia.
Qed.

Theorem preserves d D v : vlevel_wf (arity d) v ->
  (numerical (world_at d (over d D v)) <-> numerical (world_at d v)).
Proof.
  intro wf. pose proof (@scope d D v wf) as wp.
  set (b := S (D + val (ones d) v + val (ones d) (over d D v))).
  assert (h : 0 < b) by (unfold b;lia).
  rewrite (@sufficient d _ b wp ltac:(unfold b;lia)),(@sufficient d _ b wf ltac:(unfold b;lia)).
  rewrite (@successor d _ b wp h),(@successor d _ b wf h),
    <- (@cut d _ b wp h), <- (@cut d _ b wf h), (@same_cut d D v b ltac:(unfold b;lia)).
  assert (same : val [1] (over d D v) = val [1] v).
  { unfold over. cbn [vlevel_eval]. rewrite value,delay_zero. apply Nat.max_0_r. }
  now rewrite same.
Qed.

Fixpoint simulate d D n (t:machine n) : machine n :=
  match t in machine k return machine k with
  | stop b => stop b
  | query xs next => query xs (fun y => simulate d D (next (Nat.max y (val xs (mask d D)))))
  end.

Lemma simulate_run d D n (t:machine n) v :
  run (simulate d D t) v = run t (over d D v).
Proof. induction t as [b|n xs f ih];[reflexivity|]. cbn [simulate run]. apply ih. Qed.

Lemma bounded_answer d xs v : vlevel_wf (arity d) v -> depth v = 1 ->
  0 < val xs (input d) -> val xs (over d (cost xs) v) = val xs (mask d (cost xs)).
Proof.
  intros wf dep pos. unfold over. cbn [vlevel_eval]. apply Nat.max_r.
  rewrite value,(proj2 (Nat.eqb_neq (val xs (input d)) 0) ltac:(lia)).
  assert (top : forall i, nth i xs 0 <= fold_right Nat.max 0 xs).
  { clear. induction xs as [|x xs ih];intros [|i];cbn;try lia. specialize (ih i). lia. }
  pose proof (@small (arity d) xs v (fold_right Nat.max 0 xs) wf (fun i _ => top i)).
  unfold cost. lia.
Qed.

Lemma zero d xs v D : competitors d v -> val xs (input d) = 0 ->
  val xs (over d D v) = 1.
Proof.
  intros [_ [_ hit]] z. unfold over. cbn [vlevel_eval].
  rewrite value, (hit xs z),z. reflexivity.
Qed.

Print Assumptions sufficient.
Print Assumptions threshold.
Print Assumptions scope.
Print Assumptions value.
Print Assumptions same_cut.
Print Assumptions preserves.
Print Assumptions simulate_run.
Print Assumptions bounded_answer.
Print Assumptions zero.
