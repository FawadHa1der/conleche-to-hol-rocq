(** The proof shortcut compares the inferred type, including the written
    index. Its own sort test costs less than the subsequent comparison. *)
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
From Joint Require DExecTarget DExecPre.

From Joint Require Import DExecFrontStart.
From Joint Require DExecFront.

Definition raw_cost t k c d := S (DExecTarget.cost t k c d).
Definition uc n := infer_type_method (checker (2+n) ds []) empty_context.

Lemma apply_pi n e x nm bi A B :
  uc n e = Accept (EPi nm bi A B) -> uc n (EApp e x) = Accept (instantiate B x).
Proof.
  unfold uc. change (2+n) with (S (S n)).
  change (infer_step (checker (S n) ds []) (S n) ds [] false empty_context e = Accept (EPi nm bi A B) ->
    infer_step (checker (S n) ds []) (S n) ds [] false empty_context (EApp e x) = Accept (instantiate B x)).
  intro h. cbn [infer_step]. rewrite h. cbn [Syntax.bind]. now rewrite CrossBase.whnf_pi.
Qed.

Lemma prefix n t k c :
  uc n (EApp (front t) (index k c)) = Accept (post t (index k c)).
Proof.
  assert (base : uc n (start t) = Accept (both t)).
  { change (Accept (instantiate (CrossBase.plug one (EPi nameL BDefault atL (EPi nameR BDefault atR
    (over_index (EApp (EApp (EBVar 4) (EBVar 1)) (EBVar 0)))))) (family t)) = Accept (both t)).
    now rewrite inserted. }
  unfold both in base. pose proof (apply_pi (arm t true) base) as a.
  rewrite DExecFront.substitute_minor in a.
  pose proof (apply_pi (arm t false) a) as b.
  unfold instantiate in b. rewrite DExecFront.substitute_front in b.
  unfold front_type in b. pose proof (apply_pi (index k c) b) as i.
  unfold instantiate, post in i. cbn [subst] in i. rewrite DLeafSub.subst_family in i.
  exact i.
Qed.

Lemma unchecked t k c j b n :
  infer_method (inference_only (checker (2+n) ds [])) empty_context
    (gate t k c j b) = Accept (target t k c j b).
Proof.
  pose proof (prefix n t k c) as a. unfold post in a.
  pose proof (apply_pi (major j b) a) as h.
  unfold instantiate in h. cbn [subst] in h. rewrite DLeafSub.subst_family,plug_index in h.
  exact h.
Qed.

From Joint Require DExecCross.

Lemma shortcut t u k c j b d n :
  conv (S (2+n)) (gate t k c j b) (arm u d) =
  if S (spine t) <=? 2+n then conv (2+n) (target t k c j b) (statement u d)
  else Decline OutOfFuel.
Proof.
  unfold conv at 1. rewrite CrossBase.head_step_eq.
  unfold defeq_step. cbv zeta. set (rec := inference_only _).
  set (x := gate _ _ _ _ _). set (y := arm _ _).
  assert (q : core_quick rec (2+n) empty_context x y = Accept None) by reflexivity.
  assert (s : core_true_shortcut rec ds empty_context x y = Accept false) by reflexivity.
  assert (i : infer_method rec empty_context x = Accept (target t k c j b))
    by apply unchecked.
  assert (sort : sort_of rec empty_context (target t k c j b) = Accept (kind t)).
  { unfold sort_of.
    assert (h : infer_method rec empty_context (target t k c j b) = Accept (ESort (kind t)))
      by apply DExecFrontExpect.unchecked.
    rewrite h. cbn [Syntax.bind].
    unfold rec,inference_only. cbn [whnf_method].
    change (2+n) with (S (1+n)).
    rewrite CrossBase.whnf_sort by (unfold kind;apply DExecFrontSort.checked). reflexivity. }
  assert (r : infer_method rec empty_context y = Accept (statement u d))
    by apply DExecFrontExpect.arm_unchecked.
  rewrite q,s. unfold core_proof_irrel. rewrite i. cbn [Syntax.bind].
  rewrite sort. cbn [Syntax.bind]. rewrite DExecLevel.zero.
  destruct (S (spine t) <=? 2+n);[|reflexivity].
  cbn [Syntax.bind]. rewrite r. cbn [Syntax.bind].
  change (defeq_method rec empty_context (target t k c j b) (statement u d))
    with (conv (2+n) (target t k c j b) (statement u d)).
  destruct (conv _ _ _);reflexivity.
Qed.

Theorem cross t u k c j b d f :
  defeq f ds [] empty_context (gate t k c j b) (arm u d) =
    if S (DExecTarget.charge t u k c d) <=? f then Accept (DExecCross.same t u c d) else Decline OutOfFuel.
Proof.
  destruct f as [|f];[reflexivity|]. unfold defeq.
  rewrite (ArrowReader.read_supported (DLeafDecl.term_read t k c j b) ds),
    (ArrowReader.read_supported (DLeafDecl.answer_read u d) ds).
  change (conv (S f) (gate t k c j b) (arm u d) =
    if DExecTarget.charge t u k c d <=? f then Accept (DExecCross.same t u c d) else Decline OutOfFuel).
  assert (low : forall m, m < 3 -> (DExecTarget.charge t u k c d <=? m) = false)
    by (intros;apply Nat.leb_gt;unfold DExecTarget.charge;lia).
  destruct f as [|[|n]].
  1-2: rewrite low by lia;reflexivity.
  change (S (S n)) with (2+n). rewrite shortcut,DExecTarget.cross.
  destruct (Nat.leb_spec (S (spine t)) (2+n));[reflexivity|].
  unfold DExecTarget.charge. destruct (Nat.leb_spec (Nat.max (S (DExecCross.fee t u k c d)) (3+spine t)) (2+n));
    [lia|reflexivity].
Qed.

Theorem raw t k c j b d f :
  defeq f ds [] empty_context (gate t k c j b) (arm t d) =
    if raw_cost t k c d <=? f then Accept (Bool.eqb c d) else Decline OutOfFuel.
Proof. rewrite cross,DExecTarget.diagonal,DExecTarget.self. reflexivity. Qed.

Print Assumptions cross.
Print Assumptions apply_pi.
Print Assumptions prefix.
Print Assumptions unchecked.
Print Assumptions shortcut.
Print Assumptions raw.
