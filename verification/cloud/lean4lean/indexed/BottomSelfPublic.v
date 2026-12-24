(** Public thresholds, independent of the global environment. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require CrossBase AtomView ShapeBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomSelf BottomCompare.

From Joint Require Import BottomSelfBill.
From Joint Require AtomCost BottomCost BottomInfer BottomCheck.

Lemma cost G a b : BottomCost.analyze G (apply_id a b)=
  (bill a (arr b b), if same a (arr b b) then AtomCost.returns a else AtomCost.fails TypeMismatch).
Proof.
  change ((Nat.max 1 (Nat.max 1 (Nat.max 1 (bill a (arr b b)))),
    if same a (arr b b) then AtomCost.returns a else AtomCost.fails TypeMismatch) =
    (bill a (arr b b), if same a (arr b b) then AtomCost.returns a else AtomCost.fails TypeMismatch)).
  pose proof (positive a (arr b b)). f_equal. lia.
Qed.

Theorem public env G a b f :
  infer f env [] (ctx G) (body (apply_id a b)) =
    if S (bill a (arr b b)) <=? f then
      if same a (arr b b) then Accept (paint a) else Reject TypeMismatch
    else Decline OutOfFuel.
Proof.
  rewrite BottomInfer.public,cost. destruct (same a (arr b b));reflexivity.
Qed.

Theorem mismatch env G a f :
  infer f env [] (ctx G) (body (self a)) =
    if 6+L a <=? f then Reject TypeMismatch else Decline OutOfFuel.
Proof.
  destruct (double a) as [s [_ [u _]]]. unfold self. now rewrite public,s,u.
Qed.

Theorem fails_first env G a f z :
  check_defeq f env [] (ctx G) (body (self a)) z =
    if 6+L a <=? f then Reject TypeMismatch else Decline OutOfFuel.
Proof.
  unfold check_defeq. rewrite mismatch. destruct (6+L a <=? f);reflexivity.
Qed.

Theorem no_header env G a f t :
  check f env [] (ctx G) (body (self a)) (paint t) =
    if 6+L a <=? f then Reject TypeMismatch else Decline OutOfFuel.
Proof.
  unfold check. rewrite BottomCheck.sort,mismatch.
  destruct (Nat.leb_spec 2 f),(Nat.leb_spec (6+L a) f);try lia;reflexivity.
Qed.

Definition bind_fuel a := S (bill (arr a a) (arr a a)).

Theorem retag env G a f :
  infer f env [] (ctx G) (body (fixed a)) =
    if bind_fuel a <=? f then Accept (paint (arr a a)) else Decline OutOfFuel.
Proof. unfold fixed. now rewrite public,(proj2 (agrees _ _) eq_refl). Qed.

Theorem header env G a f :
  check f env [] (ctx G) (body (fixed a)) (paint (arr a a)) =
    if bind_fuel a <=? f then Accept tt else Decline OutOfFuel.
Proof.
  unfold check. rewrite BottomCheck.sort,retag. unfold bind_fuel.
  pose proof (positive (arr a a) (arr a a)).
  destruct (Nat.leb_spec 2 f),(Nat.leb_spec (S (bill (arr a a) (arr a a))) f);
    try lia;try reflexivity. cbn [Syntax.bind].
  rewrite BottomCheck.conversion,(proj2 (agrees _ _) eq_refl).
  destruct (Nat.leb_spec (bill (arr a a) (arr a a)) f);[reflexivity|lia].
Qed.

Print Assumptions cost.
Print Assumptions public.
Print Assumptions mismatch.
Print Assumptions fails_first.
Print Assumptions no_header.
Print Assumptions retag.
Print Assumptions header.
