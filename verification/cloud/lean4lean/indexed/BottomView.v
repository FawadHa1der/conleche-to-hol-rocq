(** The original bottom interpretation needs no global declarations. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import ShapeBase ArrowReader DLeafSimple DLeafAlgebra Arrows BottomWorld.
From Joint Require AtomView CrossBase AtomProof DLeafDecide BottomLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint paint (a:Arrows.tree) :=
  match a with
  | leaf i => bottom i
  | arr a b => EPi NameAnon BDefault (paint a) (paint b)
  end.

Definition body := emit bottom.

Fixpoint ctx (G:list Arrows.tree) :=
  match G with
  | [] => empty_context
  | a::xs => push_binding (ctx xs) (paint a) None
  end.

Lemma pi a : exists x y, paint a=EPi NameAnon BDefault x y.
Proof. destruct a;eexists;eexists;reflexivity. Qed.

Lemma lift a n d : Syntax.lift n d (paint a)=paint a.
Proof.
  revert d. induction a as [i|a ia b ib];intro d;[reflexivity|].
  cbn [paint Syntax.lift]. now rewrite ia,ib.
Qed.

Lemma subst a d x : Syntax.subst d x (paint a)=paint a.
Proof.
  revert d. induction a as [i|a ia b ib];intro d;[reflexivity|].
  cbn [paint Syntax.subst]. now rewrite ia,ib.
Qed.

Lemma view a : etch bottom a = paint a.
Proof.
  induction a as [i|a ia b ib];[reflexivity|].
  cbn [etch paint]. now rewrite ia,ib,lift.
Qed.

Lemma lambda a b : body (Arrows.lam a b)=ELam NameAnon BDefault (paint a) (body b).
Proof. unfold body at 1. cbn [emit]. now rewrite view. Qed.

Lemma paints a b : classify bit a=classify bit b -> paint a=paint b.
Proof.
  revert b. induction a as [i|a ia b ib];intros [j|x y] e;try discriminate;[reflexivity|].
  injection e as l r. cbn [paint]. now rewrite (ia x l),(ib y r).
Qed.

Lemma sorted env a n mode g :
  infer_step (checker (S n) env []) (S n) env [] mode g (paint a)=
  Accept (ESort (BottomLevel.rank a)).
Proof.
  revert g. induction a as [i|a ia b ib];intro g;[destruct mode;reflexivity|].
  cbn [paint infer_step BottomLevel.rank]. rewrite ia. cbn [Syntax.bind].
  rewrite CrossBase.whnf_sort by apply BottomLevel.checked. cbn [Syntax.bind].
  rewrite ib. cbn [Syntax.bind].
  rewrite CrossBase.whnf_sort by apply BottomLevel.checked. reflexivity.
Qed.

Lemma starved env a mode g :
  infer_step (checker 0 env []) 0 env [] mode g (paint a)=Decline OutOfFuel.
Proof.
  induction a as [i|a ia b ib];[destruct mode;reflexivity|].
  cbn [paint infer_step]. now rewrite ia.
Qed.

Lemma supported env a : core_supported env (paint a)=true.
Proof.
  induction a as [i|a ia b ib];[reflexivity|].
  cbn [paint core_supported]. now rewrite ia,ib.
Qed.

Print Assumptions pi.
Print Assumptions lift.
Print Assumptions subst.
Print Assumptions view.
Print Assumptions lambda.
Print Assumptions paints.
Print Assumptions sorted.
Print Assumptions starved.
Print Assumptions supported.
