(** Semantic beta paths and the public checker, beyond the compiler image.
    An evaluator that reaches a lambda by head-beta alone never needs to
    inspect a declaration or a local definition. The same is true of an
    infinite head-beta run. We make no converse claim for stuck constants,
    where the checker may invoke delta, iota, or native computation. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping PatternConfluence.
From Joint Require Import ArrowReader ArrowMachine CallReader ReadSubBeta.
From Joint Require Reopen ExecutableIota.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma raw_advance e y : raw e y ->
  exists z, VRTClosure raw y z /\
    forall env ps g f, core (S f) env ps g e = core f env ps g z.
Proof.
  intro step. destruct (raw_head step []) as (n & bi & A & b & xs & shape).
  pose proof (Reopen.spine_rebuild shape) as eq.
  change (core_apps (ELam n bi A b) xs = e) in eq. subst e.
  destruct xs as [|x xs]; [inversion step|].
  destruct (batch n bi A b x xs) as [first [p rest]].
  rewrite (raw_det p step) in rest.
  eexists. split; [exact rest|intros; apply apply_batch].
Qed.

(** Every terminating raw head path has a fixed number of batches.
    This formula includes all fuels, including unsuccessful attempts.
    It says nothing about the result of evaluating the final head. *)
Theorem batch_cost n e y : count n e y -> (forall z, ~raw y z) ->
  exists m, m <= n /\ forall env ps g fuel,
    core fuel env ps g e = core (fuel-m) env ps g y.
Proof.
  revert e y. induction n using lt_wf_ind. intros e y path nf.
  inversion path as [|k u x v step tail]; subst.
  - exists 0. split; [lia|intros;now rewrite Nat.sub_0_r].
  - destruct (raw_advance step) as [z [rest next]].
    destruct (residual rest tail nf) as [j [le c]].
    destruct (H j ltac:(lia) z y c nf) as [m [bound exact_cost]].
    exists (S m). split; [lia|].
    intros env ps g [|fuel]; [reflexivity|]. rewrite next. apply exact_cost.
Qed.

Local Lemma raw_decidable e : (exists y, raw e y) \/ (forall y, ~raw e y).
Proof.
  induction e; try solve [right; intros y s; inversion s].
  destruct IHe1 as [[x step]|normal].
  - left. exists (EApp x e2). now apply raw_app.
  - destruct e1; try solve [right; intros y s; inversion s; subst; eapply normal; eassumption].
    left. eexists. constructor.
Qed.

Theorem core_no_normal e :
  (~exists y, VRTClosure raw e y /\ forall z, ~raw y z) ->
  forall env ps g fuel, core fuel env ps g e = Decline OutOfFuel.
Proof.
  intros no env ps g fuel. revert e no.
  induction fuel as [|fuel ih]; intros e no; [reflexivity|].
  destruct (raw_decidable e) as [[y step]|normal].
  - destruct (raw_advance step) as [z [rest next]]. rewrite next. apply ih.
    intros [v [path nf]]. apply no. exists v. split; [|exact nf].
    exact (VRTC_head step (VRTC_trans rest path)).
  - exfalso. apply no. exists e. exact (conj VRTC_rfl normal).
Qed.

Local Lemma public_decline env ps g e fuel :
  core_supported env e = true -> core fuel env ps g e = Decline OutOfFuel ->
  whnf fuel env ps g e = Decline OutOfFuel.
Proof.
  destruct fuel as [|n]; [reflexivity|]. intros s c.
  unfold whnf. rewrite s. rewrite expand_core in c.
  assert (out : whnf_round_step (checker n env ps) n env ps g e = Decline OutOfFuel)
    by (unfold whnf_round_step; now rewrite c).
  change (whnf_loop (whnf_round_limit NormalReduction)
    (checker n env ps) n env ps g e = Decline OutOfFuel).
  unfold whnf_loop. destruct (whnf_round_limit NormalReduction) as [|k] eqn:l;
    [reflexivity|apply run_whnf_rounds_decline;exact out].
Qed.

Local Lemma public_quiet env ps g e y fuel :
  core_supported env e = true -> quiet y -> core fuel env ps g e = Accept y ->
  whnf fuel env ps g e = Accept y.
Proof.
  destruct fuel as [|n]; [discriminate|]. intros s q c.
  unfold whnf. rewrite s. rewrite expand_core in c.
  exact (ExecutableIota.first_round (quiet_finish q c)).
Qed.

(** Lambda endpoints have an exact threshold independent of both environments
    and the entire local context. The number of batches need not equal the
    number of semantic contractions. *)
Theorem lambda_threshold ps d e E SEnv U G A B :
  read ps d e = Some E -> VWHRedS SEnv U vpat_empty G E (VLam A B) ->
  exists y m, read ps d y = Some (VLam A B) /\
    forall env g fuel, whnf fuel env ps g e =
      if fuel <=? m then Decline OutOfFuel else Accept y.
Proof.
  intros h path.
  destruct (proj1 (@read_path_iff ps d SEnv U G e E _ h) path) as [y [r out]].
  destruct (read_lam_shape out) as (n & bi & a & b & -> & _ & _).
  destruct (count_path r) as [k c].
  assert (q : quiet (ELam n bi a b)) by (left; do 4 eexists; reflexivity).
  destruct (batch_cost c (quiet_normal q)) as [m [_ cost]].
  exists (ELam n bi a b),m. split; [assumption|].
  intros env g f. destruct (Nat.leb_spec f m).
  - apply public_decline; [exact (read_supported h env)|].
    rewrite cost. replace (f-m) with 0 by lia. reflexivity.
  - apply public_quiet; [exact (read_supported h env)|exact q|].
    rewrite cost. destruct (f-m) eqn:k'; [lia|reflexivity].
Qed.

Theorem no_beta_normal ps d e E SEnv U G :
  read ps d e = Some E ->
  (~ exists Y, VWHRedS SEnv U vpat_empty G E Y /\ VWHNF SEnv U vpat_empty G Y) ->
  forall env g fuel, whnf fuel env ps g e = Decline OutOfFuel.
Proof.
  intros h no env g fuel. apply public_decline; [exact (read_supported h env)|].
  apply core_no_normal. intros [y [path nf]]. apply no.
  destruct (@raw_reads ps d SEnv U G vpat_empty e y path E h) as [Y [out r]].
  exists Y. split; [exact r|]. exact (proj2 (@read_normal_iff ps d SEnv U G y Y out) nf).
Qed.

Print Assumptions raw_advance.
Print Assumptions batch_cost.
Print Assumptions core_no_normal.
Print Assumptions lambda_threshold.
Print Assumptions no_beta_normal.
