(** At a constructor, beta reduction exposes an identical type.
    The bounded alpha test can still fail to finish. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase GateMinors.
From Joint Require Import SyncFilter SyncDetect ShapeBase DLeafBase DExecLevel.

From Joint Require Import DExecAlphaBase DExecFrontStart.
From Joint Require DExecLevel DLeafSub DExecAlpha DExecFrontSort DExecFrontExpect.

From Joint Require DExecPre.

Lemma compare t b n : spine t <= n ->
  conv (3+n) (expected t b) (statement t b) =
  if extra (fork t t) <=? 2+n then Accept true else Decline OutOfFuel.
Proof.
  intro hi. change (3+n) with (S (2+n)).
  unfold conv. rewrite CrossBase.head_step_eq. unfold defeq_step. cbv zeta.
  set (rec := inference_only _). set (x := expected _ _). set (y := statement _ _).
  assert (q : core_quick rec (2+n) empty_context x y = Accept None) by reflexivity.
  assert (s : core_true_shortcut rec ds empty_context x y = Accept false) by reflexivity.
  assert (hx : whnf_core_method rec true empty_context x = Accept y).
  { change (Accept (core_beta (family t) [branch_index b;TwinStep.ctor b one]) =
            Accept (statement t b)).
    now rewrite DLeafSub.beta_tag. }
  assert (hy : whnf_core_method rec true empty_context y = Accept y) by reflexivity.
  rewrite q,s. cbn [Syntax.bind].
  pose proof (DExecPre.preliminary t (branch_index b) (TwinStep.ctor b one) (statement t b) n) as p.
  change (core_proof_irrel rec (2+n) empty_context x y =
    if S (S (spine t)) <=? 2+n then Accept None else Decline OutOfFuel) in p. rewrite p. rewrite (proj2 (Nat.leb_le (S (S (spine t))) (2+n)) ltac:(lia)).
  cbn [Syntax.bind]. rewrite hx,hy. cbn [Syntax.bind core_lazy_delta].
  pose proof (DExecAlpha.quick_step (2+n) empty_context (fork t t) b) as h.
  change (core_quick rec (2+n) empty_context y y =
    if extra (fork t t) <=? 2+n then Accept (Some true) else Decline OutOfFuel) in h.
  rewrite h. destruct (extra (fork t t) <=? 2+n);reflexivity.
Qed.

Print Assumptions compare.
