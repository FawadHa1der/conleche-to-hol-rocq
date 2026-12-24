(** Empty execution reflects beta. A successful whnf computation in
    the empty environment and empty local context of a readable term
    cannot have unfolded a constant or a local. This gives a converse
    to the lambda threshold by testing at just that one environment. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping PatternConfluence.
From Joint Require Import ArrowReader ArrowMachine CallReader ReadSubBeta ReadSubWhnf.
From Joint Require Reopen ExecutableIota.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Definition head_ok (e : expr) :=
  match e with EBVar _ | EConst _ _ | ELam _ _ _ _ | EPi _ _ _ _ | ESort _ => True
    | _ => False end.

Local Definition stable (e : expr) :=
  match core_spine e [] with
    | (ELam _ _ _ _, []) | (EPi _ _ _ _, _) | (ESort _, _) => True
    | _ => False end.

Local Lemma readable_head ps d e E : read ps d e = Some E ->
  forall args, head_ok (fst (core_spine e args)).
Proof.
  revert E. induction e; intros E h args; cbn [read] in h; try discriminate; try exact I.
  destruct (read ps d e1) as [f|] eqn:q; [|discriminate]. exact (IHe1 _ eq_refl _).
Qed.

Local Lemma empty_core ps d fuel : forall e E y,
  read ps d e = Some E -> core fuel [] ps empty_context e = Accept y ->
  VRTClosure raw e y /\ stable y.
Proof.
  induction fuel as [|f ih]; intros e E y rd run; [discriminate|].
  pose proof (@readable_head ps d e E rd []) as heads.
  destruct (core_spine e []) as [h args] eqn:shape.
  pose proof (Reopen.spine_rebuild shape) as eq.
  change (core_apps h args = e) in eq.
  destruct args as [|x xs].
  - change (h = e) in eq. subst e. destruct h; try contradiction.
    + destruct n; discriminate.
    + rewrite expand_core in run. unfold whnf_core_step in run.
      destruct (check_level ps l); inversion run. split; [constructor|exact I].
    + discriminate.
    + injection run as <-. split; [constructor|exact I].
    + injection run as <-. split; [constructor|exact I].
  - destruct (ExecutableIota.app_shape h x xs) as (fn & arg & eq').
    change (core_apps h (x::xs) = EApp fn arg) in eq'. rewrite eq in eq'. rewrite eq' in eq, rd, run, shape |- *.
    rewrite expand_core in run. unfold whnf_core_step in run. rewrite shape in run.
    destruct h; try contradiction.
    + destruct f, n; discriminate.
    + destruct f; [discriminate|].
      change (whnf_core_method (checker (S f) [] ps) false empty_context (ESort l))
        with (bind (check_level ps l) (fun _ => Accept (ESort l))) in run.
      destruct (check_level ps l); try discriminate.
      cbn [bind] in run. unfold core_reduce_quotient, core_reduce_recursor in run.
      rewrite eq, shape in run. injection run as <-. split; [constructor|].
      unfold stable. rewrite shape. exact I.
    + destruct f; discriminate.
    + rewrite <- eq in rd. destruct (@read_beta_batch ps d venv_empty 0 [] vpat_empty
        n b h1 h2 x xs E rd) as (Y & Z & out & _).
      assert (c : core f [] ps empty_context (core_beta (ELam n b h1 h2) (x::xs)) = Accept y).
      { destruct f; exact run. }
      destruct (ih _ _ _ out c) as [path end_ok].
      rewrite <- eq. destruct (batch n b h1 h2 x xs) as [z [step rest]].
      exact (conj (VRTC_head step (VRTC_trans rest path)) end_ok).
    + destruct f; [discriminate|].
      change (whnf_core_method (checker (S f) [] ps) false empty_context (EPi n b h1 h2))
        with (Accept (EPi n b h1 h2)) in run.
      cbn [bind] in run. unfold core_reduce_quotient, core_reduce_recursor in run.
      rewrite eq, shape in run. injection run as <-. split; [constructor|].
      unfold stable. rewrite shape. exact I.
Qed.

Local Lemma stable_round ps f e y :
  core (S f) [] ps empty_context e = Accept y -> stable y ->
  whnf_round_step (checker f [] ps) f [] ps empty_context e = Accept (WhnfDone y).
Proof.
  intros c s. unfold stable in s. rewrite expand_core in c.
  unfold whnf_round_step. rewrite c. cbn [bind].
  assert (hook : core_reduce_native y = Accept None).
  { destruct y; try reflexivity. destruct y1; try reflexivity; contradiction. }
  assert (na : core_reduce_nat (checker f [] ps) f [] empty_context y = Accept None).
  { unfold core_reduce_nat. destruct (core_spine y []) as [h xs]. destruct h; try contradiction; reflexivity. }
  assert (stop : finish_whnf_unfold [] ps y = Accept (WhnfDone y)).
  { unfold finish_whnf_unfold,core_unfold. destruct (core_spine y []) as [h xs].
    destruct h; try contradiction; reflexivity. }
  destruct y; try contradiction; try exact stop. rewrite hook. cbn [bind]. rewrite na. exact stop.
Qed.

Local Lemma stable_normal y : stable y -> forall z, ~raw y z.
Proof.
  intros s z step. destruct (raw_head step []) as (n & bi & a & b & xs & shape).
  unfold stable in s. rewrite shape in s. destruct xs; [|contradiction].
  pose proof (Reopen.spine_rebuild shape) as eq.
  change (ELam n bi a b = y) in eq. subst y. inversion step.
Qed.

Theorem empty_raw ps d e E fuel y :
  read ps d e = Some E -> whnf fuel [] ps empty_context e = Accept y ->
  VRTClosure raw e y /\ forall z, ~raw y z.
Proof.
  intros rd ok. destruct fuel as [|f]; [discriminate|].
  unfold whnf in ok. rewrite (read_supported rd []) in ok.
  change (whnf_loop (whnf_round_limit NormalReduction)
    (checker f [] ps) f [] ps empty_context e = Accept y) in ok.
  destruct (core (S f) [] ps empty_context e) as [z|err|reason] eqn:c.
  - destruct (@empty_core ps d (S f) e E z rd c) as [path s].
    unfold whnf_loop in ok. rewrite (ExecutableIota.first_round (stable_round c s)) in ok.
    injection ok as <-. exact (conj path (stable_normal s)).
  - rewrite expand_core in c.
    assert (round : whnf_round_step (checker f [] ps) f [] ps empty_context e = Reject err)
      by (unfold whnf_round_step; now rewrite c).
    unfold whnf_loop in ok. destruct (whnf_round_limit NormalReduction); [discriminate|].
    rewrite (run_whnf_rounds_reject _ _ _ _ round) in ok. discriminate.
  - rewrite expand_core in c.
    assert (round : whnf_round_step (checker f [] ps) f [] ps empty_context e = Decline reason)
      by (unfold whnf_round_step; now rewrite c).
    unfold whnf_loop in ok. destruct (whnf_round_limit NormalReduction); [discriminate|].
    rewrite (run_whnf_rounds_decline _ _ _ _ round) in ok. discriminate.
Qed.

Theorem empty_lambda_iff ps d e E SEnv U G A B :
  read ps d e = Some E ->
  (VWHRedS SEnv U vpat_empty G E (VLam A B) <->
    exists fuel y, whnf fuel [] ps empty_context e = Accept y /\
      read ps d y = Some (VLam A B)).
Proof.
  intro h. split.
  - intro path. destruct (@lambda_threshold ps d e E SEnv U G A B h path) as (y & m & q & ok).
    exists (S m), y. split; [|exact q]. rewrite ok. now rewrite (proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r _)).
  - intros (fuel & y & ok & q).
    apply (proj2 (@read_path_iff ps d SEnv U G e E _ h)).
    exists y. exact (conj (proj1 (@empty_raw ps d e E fuel y h ok)) q).
Qed.

Print Assumptions empty_raw.
Print Assumptions empty_lambda_iff.

Theorem empty_sound ps d e E fuel y SEnv U G :
  read ps d e = Some E -> whnf fuel [] ps empty_context e = Accept y ->
  exists Y, read ps d y = Some Y /\ VWHRedS SEnv U vpat_empty G E Y /\
    VWHNF SEnv U vpat_empty G Y.
Proof.
  intros h ok. destruct (@empty_raw ps d e E fuel y h ok) as [path nf].
  destruct (@raw_reads ps d SEnv U G vpat_empty e y path E h) as [Y [q s]].
  exists Y. split; [assumption|]. split; [assumption|].
  exact (proj2 (@read_normal_iff ps d SEnv U G y Y q) nf).
Qed.

(** A single successful lambda test in the empty environment certifies
    all ambient environments, at the tested fuel and at all other fuels. *)
Theorem empty_lambda_transfer ps d e E fuel n bi a b :
  read ps d e = Some E ->
  whnf fuel [] ps empty_context e = Accept (ELam n bi a b) ->
  exists m, m < fuel /\ forall env g f,
    whnf f env ps g e = if f <=? m then Decline OutOfFuel else Accept (ELam n bi a b).
Proof.
  intros h ok. destruct (@empty_sound ps d e E fuel _ venv_empty 0 [] h ok) as [Y [r [path _]]].
  cbn [read] in r.
  destruct (read ps d a) as [A|], (read ps (S d) b) as [B|]; try discriminate.
  injection r as <-.
  destruct (@lambda_threshold ps d e E venv_empty 0 [] A B h path) as (y & m & _ & cost).
  rewrite cost in ok. destruct (Nat.leb_spec fuel m); [discriminate|].
  injection ok as ->. now exists m.
Qed.

(** Replacing the empty context in the test by a local definition can
    invalidate transfer even for a fully readable source variable. *)
Example local_lambda_counterexample ps :
  let ty := ESort LZero in
  let id := ELam NameAnon BDefault ty (EBVar 0) in
  read ps 1 (EBVar 0) = Some (VBVar 0) /\
  whnf 2 [] ps (push_binding empty_context (EPi NameAnon BDefault ty ty) (Some id))
    (EBVar 0) = Accept id /\
  whnf 2 [] ps empty_context (EBVar 0) = Reject LooseBoundVariable.
Proof. repeat split. Qed.

Print Assumptions empty_sound.
Print Assumptions empty_lambda_transfer.
Print Assumptions local_lambda_counterexample.
