(** I_a I_b always reduces to I_b. With application checks disabled
    its type is computed solely from a, regardless of b. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require CrossBase AtomView ShapeBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition ident (a:Arrows.tree) := Arrows.lam a (var 0).
Definition apply_id a b := Arrows.app (ident a) (ident b).
Definition self a := apply_id a a.
Definition fixed a := apply_id (arr a a) a.
Definition L a := ShapeBase.left_depth (AtomView.shape a).
Definition R a := ShapeBase.right_depth (AtomView.shape a).

Lemma form a : body (ident a) = ELam NameAnon BDefault (paint a) (EBVar 0).
Proof. apply BottomView.lambda. Qed.

Lemma support env a : core_supported env (body (ident a))=true.
Proof. rewrite form. cbn [core_supported]. now rewrite BottomView.supported. Qed.

Lemma call_support env a b : core_supported env (body (apply_id a b))=true.
Proof.
  change (core_supported env (body (ident a)) && core_supported env (body (ident b)) = true).
  now rewrite !support.
Qed.

Theorem reduces env g a b f :
  whnf f env [] g (body (apply_id a b)) =
    if 2 <=? f then Accept (body (ident b)) else Decline OutOfFuel.
Proof.
  destruct f as [|[|n]];[reflexivity| |];unfold whnf;rewrite call_support;reflexivity.
Qed.

Theorem unchecked_ident env g a f :
  infer_method (inference_only (checker f env [])) g (body (ident a)) =
    if 1 <=? f then Accept (paint (arr a a)) else Decline OutOfFuel.
Proof.
  destruct f as [|n];[reflexivity|]. rewrite form.
  change (infer_step (checker n env []) n env [] false g
    (ELam NameAnon BDefault (paint a) (EBVar 0))=Accept (paint (arr a a))).
  cbn [infer_step nth_error push_binding bound_context binding_type]. now rewrite BottomView.lift.
Qed.

Theorem unchecked_call env g a b f :
  infer_method (inference_only (checker f env [])) g (body (apply_id a b)) =
    if 2 <=? f then Accept (paint a) else Decline OutOfFuel.
Proof.
  destruct f as [|n];[reflexivity|].
  change (infer_step (checker n env []) n env [] false g
    (EApp (body (ident a)) (body (ident b))) =
    if 2 <=? S n then Accept (paint a) else Decline OutOfFuel).
  cbn [infer_step].
  pose proof (unchecked_ident env g a (S n)) as eq.
  change (infer_step (checker n env []) n env [] false g
    (body (ident a))=Accept (paint (arr a a))) in eq.
  rewrite eq. destruct n as [|n];[reflexivity|].
  cbn [Syntax.bind paint]. rewrite CrossBase.whnf_pi.
  cbn [Syntax.bind]. unfold instantiate. now rewrite BottomView.subst.
Qed.

Print Assumptions form.
Print Assumptions support.
Print Assumptions call_support.
Print Assumptions reduces.
Print Assumptions unchecked_ident.
Print Assumptions unchecked_call.
