(** check_defeq first compares the two inferred sorts. Their universes
    denote zero, but normalization has its own right-spine fuel cost
    unless the fast syntactic comparison succeeds. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows BottomWorld BottomView.
From Joint Require BottomCheck BottomCompare CrossBase ShapeBase ShapeLevel
  AtomView BottomLevel.
From Canopy Require Cases.
From Verdict Require Conversion.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition spine a := S (ShapeBase.right_depth (AtomView.shape a)).
Definition sort a := ESort (BottomLevel.rank a).
Definition guard a b := if core_alpha_eq (sort a) (sort b) then 1
  else S (Nat.max (spine a) (spine b)).
Definition price a b := Nat.max 2 (Nat.max (guard a b) (BottomCompare.bill a b)).
Definition run env g f a b := check_defeq f env [] g (paint a) (paint b).

Lemma normalized f a : normalize_level f (BottomLevel.rank a)=
  if spine a<=?f then Accept [] else Decline OutOfFuel.
Proof.
  rewrite BottomLevel.same. unfold normalize_level,ShapeBase.kind at 1.
  rewrite ShapeLevel.clean,ShapeLevel.normal. reflexivity.
Qed.

Lemma ranks f a b : level_equiv f (BottomLevel.rank a) (BottomLevel.rank b)=
  if Nat.max (spine a) (spine b)<=?f then Accept true else Decline OutOfFuel.
Proof.
  unfold level_equiv. rewrite !normalized.
  destruct (Nat.leb_spec (spine a) f),(Nat.leb_spec (spine b) f),
    (Nat.leb_spec (Nat.max (spine a) (spine b)) f);try lia;reflexivity.
Qed.

Lemma sorts env g f a b : defeq f env [] g (sort a) (sort b)=
  if guard a b<=?f then Accept true else Decline OutOfFuel.
Proof.
  unfold guard. destruct f as [|n].
  - destruct (core_alpha_eq _ _);reflexivity.
  - change (defeq (S n) env [] g (sort a) (sort b)) with
      (defeq_method (checker (S n) env []) g (sort a) (sort b)).
    rewrite CrossBase.head_step_eq. unfold defeq_step,core_quick.
    destruct (core_alpha_eq (sort a) (sort b));[reflexivity|].
    unfold sort. rewrite ranks. change (S ?k<=?S n) with (k<=?n).
    destruct (Nat.max (spine a) (spine b)<=?n);reflexivity.
Qed.

Theorem public env g f a b :
  run env g f a b =
  if price a b<=?f then
    if BottomCompare.same a b then Accept tt else Reject NotDefinitionallyEqual
  else Decline OutOfFuel.
Proof.
  unfold run,check_defeq. rewrite !BottomCheck.header.
  unfold price. destruct (Nat.leb_spec 2 f).
  - cbn [Syntax.bind]. change (ESort (BottomLevel.rank ?x)) with (sort x).
    rewrite sorts,BottomCheck.conversion.
    destruct (Nat.leb_spec (guard a b) f),(Nat.leb_spec (BottomCompare.bill a b) f),
      (Nat.leb_spec (Nat.max 2 (Nat.max (guard a b) (BottomCompare.bill a b))) f);
      try lia;destruct (BottomCompare.same a b);reflexivity.
  - destruct (Nat.leb_spec (Nat.max 2 (Nat.max (guard a b) (BottomCompare.bill a b))) f);
      [lia|reflexivity].
Qed.

Print Assumptions normalized.
Print Assumptions ranks.
Print Assumptions sorts.
Print Assumptions public.

Lemma accepted env g f a b :
  run env g f a b=Accept tt <-> price a b<=f /\ BottomCompare.same a b=true.
Proof.
  rewrite public. destruct (Nat.leb_spec (price a b) f),(BottomCompare.same a b);
    intuition (try discriminate;try lia).
Qed.

Theorem complete env g f F U G a b : Cases.regime F false -> VCtxWF F U G ->
  (run env g f a b=Accept tt <-> price a b<=f /\ VIsDefEqU F U G (A a) (A b)).
Proof.
  intros h wg. rewrite accepted,(Conversion.declarative a b h wg). intuition discriminate.
Qed.

Theorem disagreement env g f F high U G a b : Cases.regime F high -> VCtxWF F U G ->
  (VIsDefEqU F U G (A a) (A b) /\ run env g f a b=Reject NotDefinitionallyEqual <->
    high=true /\ BottomCompare.same a b=false /\ price a b<=f).
Proof.
  intros h wg. rewrite public,(Conversion.declarative a b h wg).
  destruct (Nat.leb_spec (price a b) f),(BottomCompare.same a b);intuition (try congruence;try lia).
Qed.

(** No assumption on the left subtree. The checked budget can exceed
    the fixed raw comparison cost by arbitrarily much. *)
Theorem leaf_arrow env g f i a b :
  run env g f (leaf i) (arr a b)=
  if Nat.max 5 (3+ShapeBase.right_depth (AtomView.shape b))<=?f
    then Reject NotDefinitionallyEqual else Decline OutOfFuel.
Proof.
  rewrite public.
  assert (ne:BottomCompare.same (leaf i) (arr a b)=false) by (destruct a;reflexivity).
  assert (miss:core_alpha_eq (sort (leaf i)) (sort (arr a b))=false) by
    (destruct a;reflexivity).
  rewrite ne. unfold price,guard. rewrite miss.
  assert (eq:Nat.max 2 (Nat.max (S (Nat.max (spine (leaf i)) (spine (arr a b))))
    (BottomCompare.bill (leaf i) (arr a b)))=
    Nat.max 5 (3+ShapeBase.right_depth (AtomView.shape b))).
  { unfold spine. cbn [AtomView.shape ShapeBase.right_depth BottomCompare.bill]. lia. }
  now rewrite eq.
Qed.

Fixpoint chain n := match n with 0=>leaf 0 | S k=>arr (leaf k) (chain k) end.
Lemma depth n : ShapeBase.right_depth (AtomView.shape (chain n))=n.
Proof. induction n;cbn [chain AtomView.shape ShapeBase.right_depth];congruence. Qed.

Theorem gap env g F high U G n i a : Cases.regime F high -> VCtxWF F U G ->
  let x:=leaf i in let y:=arr a (chain (2+n)) in
  (VIsDefEqU F U G (A x) (A y) <-> high=true) /\
  (forall f,Conversion.raw env g f x y =
    if 5<=?f then Accept false else Decline OutOfFuel) /\
  (forall f,run env g f x y =
    if 5+n<=?f then Reject NotDefinitionallyEqual else Decline OutOfFuel).
Proof.
  intros h wg x y.
  destruct (Conversion.contrast env g i a (chain (2+n)) h wg) as [eq raw].
  split;[exact eq|]. split;[exact raw|]. intro f.
  unfold x,y. rewrite leaf_arrow,depth. replace (Nat.max 5 (3+(2+n))) with (5+n) by lia.
  reflexivity.
Qed.

Print Assumptions accepted.
Print Assumptions complete.
Print Assumptions disagreement.
Print Assumptions leaf_arrow.
Print Assumptions depth.
Print Assumptions gap.
