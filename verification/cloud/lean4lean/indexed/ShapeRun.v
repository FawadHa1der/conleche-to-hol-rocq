(** Tree shape and written choice are both invisible to public reduction
    time. Compare the actual answer with the unique active normal form. *)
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
From Joint Require Import ShapeBase.

From Joint Require Import TwinCore DecisionCost LabelledProgram.
From LeanPort Require Import StrongTyping PatternConfluence.
From Joint Require ShapeDecl.

Lemma dispatch t i j b ps g n :
  core (S (S n)) ds ps g
    (TwinStep.call one (ShapeBase.family t) (ShapeBase.arm t true) (ShapeBase.arm t false) i (major j b)) =
  if S j <=? n then core n ds ps g (ShapeBase.arm t b) else Decline OutOfFuel.
Proof.
  etransitivity;[exact (@TwinCore.run ds ps g twin one eq_refl (ShapeBase.family t)
    (ShapeBase.arm t true) (ShapeBase.arm t false) i (major j b) [] n)|].
  unfold core_to_constructor. rewrite major_cost. unfold timed.
  destruct (S j <=? n);[|reflexivity].
  destruct b;[exact (@TwinCore.arm ds ps g one (ShapeBase.family t) (ShapeBase.arm t true) (ShapeBase.arm t false)
    i (major j true) [] n true)|exact (@TwinCore.arm ds ps g one (ShapeBase.family t) (ShapeBase.arm t true) (ShapeBase.arm t false) i (major j false) [] n false)].
Qed.

Theorem ambient ps g t k c j b f :
  whnf f ds ps g (ShapeBase.gate t k c j b) = timed (3+j) f (ShapeBase.arm t b).
Proof.
  destruct f as [|f];[reflexivity|].
  assert (work : core (S f) ds ps g (ShapeBase.gate t k c j b) =
      timed (3+j) (S f) (ShapeBase.arm t b)).
  { destruct f as [|n];[reflexivity|]. unfold ShapeBase.gate. rewrite dispatch.
    unfold timed. change (3+j <=? S (S n)) with (S j <=? n).
    destruct (Nat.leb_spec (S j) n);[|reflexivity].
    destruct n;[lia|reflexivity]. }
  unfold whnf. rewrite (ArrowReader.read_supported (ShapeDecl.term_read t k c j b) ds).
  rewrite DecisionCost.finish;[exact work|].
  rewrite work. unfold timed. destruct (_ <=? _);[right|now left].
  exists (ShapeBase.arm t b). split;[reflexivity|split;reflexivity].
Qed.

Theorem public t k c j b f :
  whnf f ds [] empty_context (ShapeBase.gate t k c j b) =
    timed (3+j) f (ShapeBase.arm t b).
Proof. apply ambient. Qed.

Theorem result_read ps g E U G t k c j b f Z :
  (exists y, whnf f ds ps g (ShapeBase.gate t k c j b) = Accept y /\
     read [] 0 y = Some Z) <->
  3+j <= f /\
    (VWHRedS E U (JointPatterns.rules ds) G (ShapeDecl.term t k c j b) Z /\ VWHNF E U (JointPatterns.rules ds) G Z).
Proof.
  rewrite ambient, ShapeDecl.active. unfold timed.
  destruct (Nat.leb_spec (3+j) f).
  - split.
    + intros [y [h r]]. injection h as <-. rewrite ShapeDecl.answer_read in r.
      injection r as <-. auto.
    + intros [_ ->]. exists (ShapeBase.arm t b). auto using ShapeDecl.answer_read.
  - split;[intros [y [bad _]];discriminate|intros [bad _];lia].
Qed.

Print Assumptions dispatch.
Print Assumptions ambient.
Print Assumptions public.
Print Assumptions result_read.
