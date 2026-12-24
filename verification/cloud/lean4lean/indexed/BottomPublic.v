(** Executable decision procedures for the original translation.
    The executable and semantic environments can vary independently.
    There are no global references in this fragment. *)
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
From Joint Require BottomCheck BottomRaw.
From Joint Require Import LabelledProgram.
From LeanPort Require Import PatternConfluence.
From Joint Require BottomDecision BottomProgram BottomNormal.
Section Ambient.
Variable env : environment.

Lemma infer_success G t f :
  (exists a, infer f env [] (ctx G) (body t)=Accept a) <->
  S (fst (analyze G t)) <= f /\ DLeafDecide.synth bit G t<>None.
Proof.
  rewrite BottomInfer.public,<-BottomCost.source.
  destruct (analyze G t) as [k [b|e]];cbn [meaning fst snd].
  all: destruct (Nat.leb_spec (S k) f);split.
  all: try (intros [a eq];discriminate).
  all: try (intros [bad h];first [lia|congruence]).
  - intros. split;[assumption|discriminate].
  - intros. eexists. reflexivity.
Qed.

Context {E:VEnv} (wf:VEnvWF E) (inj:DefEqInjectivity E).
Variable U : nat.

Theorem inference G t f :
  (exists X, infer f env [] (ctx G) (body t)=Accept X) <->
  S (fst (analyze G t))<=f /\
  VExprWF E U (BottomWorld.telescope G) (labelled B t).
Proof. rewrite infer_success. now rewrite (@BottomProgram.inhabits E wf inj U G t). Qed.

Theorem checking G t a f :
  check f env [] (ctx G) (body t) (paint a)=Accept tt <->
  BottomCheck.price (analyze G t) a<=f /\
  VHasType E U (BottomWorld.telescope G) (labelled B t) (A a).
Proof. rewrite BottomCheck.accepted. now rewrite (@BottomProgram.accepted E wf inj U G t a). Qed.

Theorem equality G t u f :
  BottomDecision.test env G t u f=Accept tt <->
  fst (BottomDecision.forecast G t u)<=f /\
  VIsDefEqU E U (BottomWorld.telescope G) (labelled B t) (labelled B u).
Proof. rewrite BottomDecision.accepted. now rewrite (@BottomProgram.decision E wf inj U G t u). Qed.

End Ambient.

Print Assumptions infer_success.
Print Assumptions inference.
Print Assumptions checking.
Print Assumptions equality.
