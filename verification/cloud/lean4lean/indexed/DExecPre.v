(** The target is an application of the type family. Before reaching
    the product comparison the checker inspects the successor sort. *)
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
From Joint Require Import SyncFilter SyncDetect ShapeBase DLeafBase DExecLevel.

From Joint Require DLeafSub DExecLevel ShapeCompare DExecFrontSort DExecFrontExpect DLeafDecl.

Lemma sort_kind t : check_level [] (LSucc (kind t)) = Accept tt.
Proof. exact (DExecFrontSort.checked (fork t t)). Qed.

Lemma preliminary t x y d n :
  core_proof_irrel (inference_only (checker (2+n) ds [])) (2+n) empty_context
    (EApp (EApp (family t) x) y) d =
    if S (S (spine t)) <=? 2+n then Accept None else Decline OutOfFuel.
Proof.
  set (rec := inference_only (checker (2+n) ds [])).
  assert (i : infer_method rec empty_context (EApp (EApp (family t) x) y) = Accept (ESort (kind t)))
    by apply DExecFrontExpect.unchecked.
  assert (s : sort_of rec empty_context (ESort (kind t)) = Accept (LSucc (kind t))).
  { unfold sort_of.
    assert (h : infer_method rec empty_context (ESort (kind t)) = Accept (ESort (LSucc (kind t)))).
    { change (Syntax.bind (check_level [] (kind t)) (fun _ => Accept (ESort (LSucc (kind t)))) =
        Accept (ESort (LSucc (kind t)))).
      unfold kind. now rewrite DExecFrontSort.checked. }
    rewrite h. cbn [Syntax.bind].
    assert (w : whnf_method rec empty_context (ESort (LSucc (kind t))) = Accept (ESort (LSucc (kind t))))
      by exact (@CrossBase.whnf_sort (1+n) ds [] empty_context _ (sort_kind t)).
    now rewrite w. }
  unfold core_proof_irrel. rewrite i. cbn [Syntax.bind]. rewrite s. cbn [Syntax.bind]. rewrite DExecLevel.higher.
  destruct (S (S (spine t)) <=? 2+n);reflexivity.
Qed.

Print Assumptions sort_kind.
Print Assumptions preliminary.
