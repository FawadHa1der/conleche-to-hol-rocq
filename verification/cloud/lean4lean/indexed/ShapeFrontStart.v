(** The cost contributed by the return universe of the motive. *)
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
From Joint Require Import SyncFilter SyncDetect ShapeBase.

From Joint Require Import ShapeFrontSort.
From Joint Require ShapeSub ShapeLevel.

Definition start t := EApp (EConst nameF [one]) (family t).
Definition post t i := EPi LimitGate.major BDefault (fibre i)
  (EApp (EApp (family t) (lift 1 0 i)) (EBVar 0)).
Definition front_type t := EPi ix BDefault (eT one) (post t (EBVar 0)).
Definition expected t b := EApp (EApp (family t) (branch_index b)) (TwinStep.ctor b one).
Definition both t := EPi nameL BDefault (expected t true)
  (EPi nameR BDefault (expected t false) (front_type t)).
Definition required := EPi ix BDefault (eT one)
  (EPi LimitGate.major BDefault (fibre (EBVar 0)) (ESort LZero)).

Lemma inserted t :
  instantiate (CrossBase.plug one (EPi nameL BDefault atL (EPi nameR BDefault atR
    (over_index (EApp (EApp (EBVar 4) (EBVar 1)) (EBVar 0)))))) (family t) = both t.
Proof.
  change (EPi nameL BDefault (expected t true)
    (EPi nameR BDefault
      (EApp (EApp (lift 1 0 (family t)) (branch_index false)) (TwinStep.ctor false one))
      (EPi ix BDefault (eT one) (EPi LimitGate.major BDefault (fibre (EBVar 0))
         (EApp (EApp (lift 4 0 (family t)) (EBVar 1)) (EBVar 0))))) = both t).
  rewrite !ShapeSub.lift_family. reflexivity.
Qed.

Lemma peel n g nm ty u v :
  core_alpha_eq ty ty = true ->
  core_alpha_eq (EPi nm BDefault ty u) (EPi NameAnon BDefault ty v) = false ->
  defeq_method (checker (S (S n)) ds []) g (EPi nm BDefault ty u) (EPi NameAnon BDefault ty v) =
  defeq_method (checker (S n) ds []) (push_binding g ty None) u v.
Proof.
  intros a b. rewrite CrossBase.head_step_eq at 1.
  unfold defeq_step,core_quick. rewrite b.
  cbn [inference_only defeq_method]. rewrite CrossBase.defeq_alpha by exact a.
  destruct (defeq_method (checker (S n) ds []) (push_binding g ty None) u v);reflexivity.
Qed.

Lemma universe t n : conv (3+n) required (family_type t) =
  level_equiv n LZero (kind t).
Proof.
  unfold conv. unfold required,family_type.
  assert (h : forall g,
    defeq_method (checker (S n) ds []) g (ESort LZero) (ESort (kind t)) =
    level_equiv n LZero (kind t)).
  { intro g. rewrite CrossBase.head_step_eq. unfold defeq_step.
    assert (e : core_quick (inference_only (checker n ds [])) n g
      (ESort LZero) (ESort (kind t)) =
      (ok <- level_equiv n LZero (kind t) ;; Accept (Some ok))) by reflexivity.
    cbv zeta. rewrite e. destruct (level_equiv _ _ _);reflexivity. }
  change (3+n) with (S (S (S n))). rewrite !peel by reflexivity. apply h.
Qed.

Lemma base t f : synth f (start t) = timed (5+right_depth t) f (both t).
Proof.
  destruct f as [|[|n]];[reflexivity|reflexivity|].
  assert (h : synth (S (S n)) (family t) = Accept (family_type t))
    by exact (family_sort t n true empty_context).
  unfold start. rewrite GateMinors.application,h.
  change ((_ <- (ok <- conv (S n) required (family_type t) ;;
           require ok TypeMismatch) ;;
           Accept (instantiate (CrossBase.plug one
             (EPi nameL BDefault atL (EPi nameR BDefault atR
              (over_index (EApp (EApp (EBVar 4) (EBVar 1)) (EBVar 0)))))) (family t)))
        = timed (5+right_depth t) (S (S n)) (both t)).
  rewrite inserted. destruct n as [|[|n]];[reflexivity|reflexivity|].
  change (S (S (S n))) with (3+n). rewrite universe,ShapeLevel.reverse_zero.
  unfold timed. change (5+right_depth t <=? S (3+n)) with (S (right_depth t) <=? n).
  destruct (S (right_depth t) <=? n);reflexivity.
Qed.

Print Assumptions inserted.
Print Assumptions peel.
Print Assumptions universe.
Print Assumptions base.
