(** Dispatch only needs the major, even with an index-dependent motive.
    Compare the public result to the unique active LeanPort normal form. *)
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
From Joint Require Import SyncFilter SyncDetect Motive.

From Joint Require Import TwinCore DecisionCost LabelledProgram.
From LeanPort Require Import StrongTyping PatternConfluence.
From Joint Require MotiveDecl.

Lemma dispatch i j b ps g n :
  core (S (S n)) ds ps g
    (TwinStep.call one Motive.family (Motive.arm true) (Motive.arm false) i (major j b)) =
  if S j <=? n then core n ds ps g (Motive.arm b) else Decline OutOfFuel.
Proof.
  etransitivity;[exact (@TwinCore.run ds ps g twin one eq_refl Motive.family
    (Motive.arm true) (Motive.arm false) i (major j b) [] n)|].
  unfold core_to_constructor. rewrite major_cost. unfold timed.
  destruct (S j <=? n);[|reflexivity].
  destruct b;[exact (@TwinCore.arm ds ps g one Motive.family (Motive.arm true) (Motive.arm false)
    i (major j true) [] n true)|exact (@TwinCore.arm ds ps g one Motive.family (Motive.arm true) (Motive.arm false) i (major j false) [] n false)].
Qed.

Theorem public k c j b f :
  whnf f ds [] empty_context (Motive.gate k c j b) = timed (3+j) f (Motive.arm b).
Proof.
  destruct f as [|f];[reflexivity|].
  assert (work : core (S f) ds [] empty_context (Motive.gate k c j b) =
      timed (3+j) (S f) (Motive.arm b)).
  { destruct f as [|n];[reflexivity|]. unfold Motive.gate. rewrite dispatch.
    unfold timed. change (3+j <=? S (S n)) with (S j <=? n).
    destruct (Nat.leb_spec (S j) n);[|reflexivity].
    destruct n;[lia|reflexivity]. }
  unfold whnf. rewrite (ArrowReader.read_supported (MotiveDecl.term_read k c j b) ds).
  rewrite DecisionCost.finish;[exact work|].
  rewrite work. unfold timed. destruct (_ <=? _);[right|now left].
  exists (Motive.arm b). split;[reflexivity|split;reflexivity].
Qed.

Theorem result_read E U G k c j b f Z :
  (exists y, whnf f ds [] empty_context (Motive.gate k c j b) = Accept y /\
     read [] 0 y = Some Z) <->
  3+j <= f /\
    (VWHRedS E U (JointPatterns.rules ds) G (MotiveDecl.term k c j b) Z /\ VWHNF E U (JointPatterns.rules ds) G Z).
Proof.
  rewrite public, MotiveDecl.active. unfold timed.
  destruct (Nat.leb_spec (3+j) f).
  - split.
    + intros [y [h r]]. injection h as <-. rewrite MotiveDecl.answer_read in r.
      injection r as <-. auto.
    + intros [_ ->]. exists (Motive.arm b). auto using MotiveDecl.answer_read.
  - split;[intros [y [bad _]];discriminate|intros [bad _];lia].
Qed.

Print Assumptions dispatch.
Print Assumptions public.
Print Assumptions result_read.
