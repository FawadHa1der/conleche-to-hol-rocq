(** Retagging just the operator repairs the public equality in either
    order. The inference threshold alone need not suffice. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import ShapeBase ArrowReader DLeafSimple DLeafAlgebra Arrows BottomWorld.
From Joint Require AtomView CrossBase AtomProof DLeafDecide BottomLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomView.
From Joint Require ShapeCrossMiss.
From Joint Require BottomCross BottomCompare.
From Joint Require Import AtomCost.
From Joint Require Import BottomCost.
From Joint Require BottomInfer.
From Joint Require BottomCheck.
From Joint Require Import BottomCompare BottomSelf BottomSelfBill BottomSelfPublic BottomSelfRaw.

Lemma ident_type env G a f :
  infer f env [] (ctx G) (body (ident a)) =
    if 2 <=? f then Accept (paint (arr a a)) else Decline OutOfFuel.
Proof. rewrite BottomInfer.public. reflexivity. Qed.

Theorem checked env G a f :
  check_defeq f env [] (ctx G) (body (fixed a)) (body (ident a)) =
    (if repair a <=? f then Accept tt else Decline OutOfFuel) /\
  check_defeq f env [] (ctx G) (body (ident a)) (body (fixed a)) =
    (if repair a <=? f then Accept tt else Decline OutOfFuel).
Proof.
  destruct (repaired env (ctx G) a f) as [lr rl].
  unfold check_defeq. rewrite retag,ident_type.
  pose proof (positive (arr a a) (arr a a)) as pos.
  assert (lo : 2<=bind_fuel a /\ bind_fuel a<=repair a /\
    bill (arr a a) (arr a a)<bind_fuel a) by (unfold bind_fuel,repair;lia).
  destruct (Nat.leb_spec (bind_fuel a) f),(Nat.leb_spec 2 f);try lia.
  - cbn [Syntax.bind]. rewrite BottomCheck.conversion,(proj2 (agrees _ _) eq_refl).
    rewrite (proj2 (Nat.leb_le (bill (arr a a) (arr a a)) f) ltac:(lia)). cbn [Syntax.bind require].
    rewrite lr,rl. destruct (repair a <=? f);split;reflexivity.
  - rewrite (proj2 (Nat.leb_gt (repair a) f) ltac:(lia));split;reflexivity.
  - rewrite (proj2 (Nat.leb_gt (repair a) f) ltac:(lia));split;reflexivity.
Qed.

Print Assumptions ident_type.
Print Assumptions checked.
