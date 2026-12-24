(** Types with a separate fibre bit at each source atom. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows.
From Joint Require ShapeCompare ShapeCrossMiss ShapeFrontSort MotiveUnder CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint shape (a:Arrows.tree) :=
  match a with
  | leaf _ => ShapeBase.leaf
  | arr l r => fork (shape l) (shape r)
  end.

Section Bit.
Variable bit : nat -> bool.
Fixpoint paint a :=
  match a with
  | leaf i => tag_type (bit i)
  | arr l r => EPi NameAnon BDefault (paint l) (paint r)
  end.

Lemma lift a n d : Syntax.lift n d (paint a)=paint a.
Proof.
  revert d. induction a as [i|a ia b ib];intro d;[cbn [paint];destruct (bit i);reflexivity|].
  cbn [paint Syntax.lift]. now rewrite ia,ib.
Qed.

Lemma subst a d x : Syntax.subst d x (paint a)=paint a.
Proof.
  revert d. induction a as [i|a ia b ib];intro d;[cbn [paint];destruct (bit i);reflexivity|].
  cbn [paint Syntax.subst]. now rewrite ia,ib.
Qed.

Lemma view a p : (forall i, p i = label_type bit i) -> etch p a = paint a.
Proof.
  intro same. induction a as [i|a ia b ib];[apply same|].
  cbn [etch paint]. now rewrite ia,ib,lift.
Qed.

Lemma sorted a n mode g :
  ShapeFrontSort.step n mode g (paint a)=Accept (ESort (univ (shape a))).
Proof.
  revert g. induction a as [i|a ia b ib];intro g.
  - cbn [paint]. destruct mode,(bit i);reflexivity.
  - unfold ShapeFrontSort.step in *. cbn [paint shape infer_step univ].
    rewrite ia. cbn [Syntax.bind].
    rewrite CrossBase.whnf_sort by apply ShapeFrontSort.checked. cbn [Syntax.bind].
    rewrite ib. cbn [Syntax.bind].
    rewrite CrossBase.whnf_sort by apply ShapeFrontSort.checked. reflexivity.
Qed.

Lemma tiny a g :
  infer_step (checker 0 ds []) 0 ds [] false g (paint a) = Decline OutOfFuel.
Proof. induction a;[reflexivity|]. cbn [paint infer_step]. now rewrite IHa1. Qed.

Lemma eqb a b : expr_eqb (paint a) (paint b)=true <-> classify bit a = classify bit b.
Proof.
  revert b. induction a as [i|a ia b ib];intros [j|x y].
  - cbn [paint classify]. destruct (bit i),(bit j);split;intros;try reflexivity;discriminate.
  - split;discriminate.
  - split;discriminate.
  - cbn [paint expr_eqb classify]. rewrite Bool.andb_true_iff,ia,ib. intuition congruence.
Qed.

Lemma eager p t : is_eager_reduce_argument (emit p t)=false.
Proof. destruct t as [i|a b|[i|a b|[] x] y];reflexivity. Qed.

End Bit.

Print Assumptions lift.
Print Assumptions subst.
Print Assumptions view.
Print Assumptions sorted.
Print Assumptions tiny.
Print Assumptions eqb.
Print Assumptions eager.
