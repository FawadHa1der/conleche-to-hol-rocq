(** Read the executable header and body into the declarative language. *)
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
From LeanPort Require Import Primitives.
From Joint Require Import PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  LabelledProgram CallReader MotiveDeclHistory Universal DLeafMachine.
From Joint Require BottomCheck GateAdmit.

Definition add (e:environment) n s t a := entry s n [] (paint a) (body t)::e.
Definition input n s t a := submit s n [] (paint a) (body t).

Lemma read_header a : read [] 0 (paint a) = Some (A a).
Proof. rewrite <-BottomView.view. exact (etch_read a (readable [] 0)). Qed.

Lemma read_body t : Arrows.scoped 0 t -> read [] 0 (body t) = Some (labelled B t).
Proof. intro sc. exact (emit_read (readable [] 0) sc). Qed.

Definition floor s a :=
  match s with theorem => Nat.max 2 (S (right_depth (AtomView.shape a))) | _ => 2 end.

Definition budget s t a := Nat.max (floor s a) (BottomCheck.price (analyze [] t) a).
Definition cost s t a := match s with assumption => 2 | _ => budget s t a end.

Print Assumptions read_header.
Print Assumptions read_body.
