(** Raw proof comparison asks for a type in the inference-only mode.
    The computed major is never checked against that type. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase ArrowReader DecisionCost.
From Joint Require Import SyncFilter SyncDetect Motive.
From Joint Require Import MotiveInfer.
From Joint Require MotiveUnder.

From Joint Require MotiveCompare MotiveDecl.

Lemma unchecked k c j b n :
  infer_method (inference_only (checker (2+n) ds [])) empty_context
    (gate k c j b) = Accept (target k c j b).
Proof.
  change (Accept (EApp (EApp Motive.family
    (subst 0 (major j b) (lift 1 0 (index k c)))) (major j b)) = Accept (target k c j b)).
  now rewrite plug_index.
Qed.

Lemma shortcut k c j b d n :
  conv (S (2+n)) (gate k c j b) (arm d) =
    conv (2+n) (target k c j b) (statement d).
Proof.
  unfold conv at 1. rewrite CrossBase.head_step_eq.
  unfold defeq_step. cbv zeta. set (rec := inference_only _).
  set (x := gate _ _ _ _). set (y := arm d).
  assert (q : core_quick rec (2+n) empty_context x y = Accept None) by reflexivity.
  assert (s : core_true_shortcut rec ds empty_context x y = Accept false) by reflexivity.
  assert (proof : core_proof_irrel rec (2+n) empty_context x y =
    (ok <- conv (2+n) (target k c j b) (statement d) ;; Accept (Some ok))).
  { unfold core_proof_irrel.
    assert (i : infer_method rec empty_context x = Accept (target k c j b)) by apply unchecked.
    rewrite i. destruct d;reflexivity. }
  rewrite q,s,proof. destruct (conv (2+n) (target k c j b) (statement d));reflexivity.
Qed.

Theorem raw k c j b d f :
  defeq f ds [] empty_context (gate k c j b) (arm d) =
    if S (cost k) <=? f then Accept (Bool.eqb c d) else Decline OutOfFuel.
Proof.
  destruct f as [|f];[reflexivity|]. unfold defeq.
  rewrite (ArrowReader.read_supported (MotiveDecl.term_read k c j b) ds),
    (ArrowReader.read_supported (MotiveDecl.answer_read d) ds).
  change (conv (S f) (gate k c j b) (arm d) =
    if cost k <=? f then Accept (Bool.eqb c d) else Decline OutOfFuel).
  destruct f as [|[|n]];try reflexivity.
  change (S (S n)) with (2+n). rewrite shortcut. apply MotiveCompare.compare.
Qed.

Print Assumptions unchecked.
Print Assumptions shortcut.
Print Assumptions raw.
