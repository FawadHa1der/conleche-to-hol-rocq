(** Reflexive comparison of the closed minor headers. *)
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

From Joint Require Import DExecAlphaBase.
From Joint Require ShapeCompare.

Lemma quick_step n g t d :
  core_quick (inference_only (checker n ds [])) n g (at_tag t d) (at_tag t d) =
  if extra t <=? n then Accept (Some true) else Decline OutOfFuel.
Proof.
  revert n g. induction t as [|a ih b jh];intros n g.
  - destruct d; reflexivity.
  - unfold core_quick at 1,core_alpha_eq at 1. rewrite size. cbn [fst extra].
    destruct (nodes (fork a b) <=? 256) eqn:ok;[reflexivity|].
    unfold at_tag. rewrite ShapeCompare.fixed_pair.
    fold (at_tag a d) (at_tag b d).
    change (defeq_method (inference_only ?k)) with (defeq_method k).
    destruct n as [|n];[reflexivity|].
    rewrite !CrossBase.head_step_eq. unfold defeq_step. cbv zeta. rewrite ih,jh.
    change (S (Nat.max (extra a) (extra b)) <=? S n) with
      (Nat.max (extra a) (extra b) <=? n).
    destruct (Nat.leb_spec (extra a) n),(Nat.leb_spec (extra b) n),
      (Nat.leb_spec (Nat.max (extra a) (extra b)) n);try lia;reflexivity.
Qed.

Lemma same n g t d :
  defeq_method (checker n ds []) g (at_tag t d) (at_tag t d) =
  if S (extra t) <=? n then Accept true else Decline OutOfFuel.
Proof.
  destruct n as [|n];[reflexivity|].
  rewrite CrossBase.head_step_eq. unfold defeq_step. cbv zeta. rewrite quick_step.
  change (S (extra t) <=? S n) with (extra t <=? n).
  destruct (extra t <=? n);reflexivity.
Qed.

Print Assumptions quick_step.
Print Assumptions same.
