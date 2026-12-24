(** Mixed motives and public weak-head answers. Observing both
    selected arms determines the full pattern, even though each arm
    individually forgets whether an index was live. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitHistory LimitDependent
  LimitGate LimitTelescope TwinTyped TwinHead TwinStep TwinCore BodyChecks
  Arrows WeakHead LabelledProgram ReadSubBeta JointPatterns JointNormal JointRest
  SwitchKey SwitchTyping DecisionPaint DecisionCost DecisionTree DecisionActive
  DecisionTrace NestedCore JointRoute DecisionTyping DecisionIndex SyncTyping
  JointPublic DecisionChurch SyncSample ShapeBase DLeafBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require MotiveDecl.
From Joint Require Import DLeafDecl DLeafExact.
From Joint Require DecisionRigid.

From Joint Require TwinSpectrumOpen ShapeDecl ShapeDeclExact MotiveDeclExact.

From Joint Require Import DLeafAlgebra.

From Joint Require Import DLeafPattern.
From LeanPort Require Import Universes Declarations.
From Joint Require Import IotaRun SyncChoice.
From Joint Require CrossBase.

Definition family t := SwitchKey.lam (eT one) (SwitchKey.lam (ShapeBase.fibre (EBVar 0))
  (raw (product t t) 1)).
Definition statement x := emit (arrow x x).
Definition arm t b := SwitchKey.lam (emit (instantiate t b)) (EBVar 0).
Definition gate t k c j b :=
  TwinStep.call one (family t) (arm t true) (arm t false) (index k c) (major j b).

Definition D t := VLam (LimitDecl.T v) (VLam (H (VBVar 0)) (DLeafPattern.view (product t t) 1)).
Definition header x := denote (arrow x x).
Definition answer t b := VLam (denote (instantiate t b)) (VBVar 0).
Definition term t k c j b :=
  spine v (D t) (answer t true) (answer t false) (written k c) (proof_term j b).

Lemma beta_tag t d x :
  core_beta (family t) [branch_index d;x] = statement (instantiate t d).
Proof. exact (DLeafPattern.beta (product t t) d 0 x). Qed.

Lemma family_read t : read [] 0 (family t) = Some (D t).
Proof.
  unfold family, SwitchKey.lam. cbn [read]. now rewrite readable.
Qed.

Lemma header_read x : read [] 0 (statement x) = Some (header x).
Proof. apply emitted. Qed.

Lemma answer_read t b : read [] 0 (arm t b) = Some (answer t b).
Proof. unfold arm, SwitchKey.lam. cbn [read]. now rewrite emitted. Qed.

Lemma term_read t k c j b :
  read [] 0 (gate t k c j b) = Some (term t k c j b).
Proof.
  cbn [gate TwinStep.call read].
  now rewrite index_read, major_read, !answer_read, family_read.
Qed.

Lemma route t k c j b : path ds (term t k c j b) (answer t b).
Proof.
  replace (answer t b) with (side b (answer t true) (answer t false)) by (destruct b;reflexivity).
  refine (VRTC_tail _ (second [v] (D t) (answer t true) (answer t false) (written k c) b [v] twin)).
  exact (JointRest.forced (twin_demand _ _ _ _ _ twin) (MotiveDecl.major_reduces j b)).
Qed.

Theorem active E U G t k c j b Z :
  (VWHRedS E U (rules ds) G (term t k c j b) Z /\ VWHNF E U (rules ds) G Z
    <-> Z = answer t b).
Proof.
  rewrite paths,normal.
  assert (stop : still ds (answer t b)) by (intros z step;inversion step).
  split.
  - intros [p nf]. exact (unique_end (route t k c j b) stop p nf).
  - intros ->. exact (conj (route t k c j b) stop).
Qed.

Lemma dispatch t i j b ps g n :
  core (S (S n)) ds ps g
    (TwinStep.call one (family t) (arm t true) (arm t false) i (major j b)) =
  if S j <=? n then core n ds ps g (arm t b) else Decline OutOfFuel.
Proof.
  etransitivity;[exact (@TwinCore.run ds ps g twin one eq_refl (family t)
    (arm t true) (arm t false) i (major j b) [] n)|].
  unfold core_to_constructor. rewrite major_cost. unfold timed.
  destruct (S j <=? n);[|reflexivity].
  destruct b;[exact (@TwinCore.arm ds ps g one (family t) (arm t true) (arm t false)
    i (major j true) [] n true)|exact (@TwinCore.arm ds ps g one (family t) (arm t true) (arm t false) i (major j false) [] n false)].
Qed.

Theorem ambient ps g t k c j b f :
  whnf f ds ps g (gate t k c j b) = timed (3+j) f (arm t b).
Proof.
  destruct f as [|f];[reflexivity|].
  assert (work : core (S f) ds ps g (gate t k c j b) =
      timed (3+j) (S f) (arm t b)).
  { destruct f as [|n];[reflexivity|]. unfold gate. rewrite dispatch.
    unfold timed. change (3+j <=? S (S n)) with (S j <=? n).
    destruct (Nat.leb_spec (S j) n);[|reflexivity].
    destruct n;[lia|reflexivity]. }
  unfold whnf. rewrite (ArrowReader.read_supported (term_read t k c j b) ds).
  rewrite DecisionCost.finish;[exact work|].
  rewrite work. unfold timed. destruct (_ <=? _);[right|now left].
  exists (arm t b). split;[reflexivity|split;reflexivity].
Qed.

Theorem public t k c j b f :
  whnf f ds [] empty_context (gate t k c j b) =
    timed (3+j) f (arm t b).
Proof. apply ambient. Qed.

Theorem result_read ps g E U G t k c j b f Z :
  (exists y, whnf f ds ps g (gate t k c j b) = Accept y /\
     read [] 0 y = Some Z) <->
  3+j <= f /\
    (VWHRedS E U (JointPatterns.rules ds) G (term t k c j b) Z /\ VWHNF E U (JointPatterns.rules ds) G Z).
Proof.
  rewrite ambient, active. unfold timed.
  destruct (Nat.leb_spec (3+j) f).
  - split.
    + intros [y [h r]]. injection h as <-. rewrite answer_read in r.
      injection r as <-. auto.
    + intros [_ ->]. exists (arm t b). auto using answer_read.
  - split;[intros [y [bad _]];discriminate|intros [bad _];lia].
Qed.


Theorem distinguish tr E t u :
  chunks ds -> certified ds tr E ->
  (answer t true = answer u true /\ answer t false = answer u false <-> t = u).
Proof.
  intros formed state. split;[|intros ->;auto].
  assert (test : forall b, answer t b = answer u b -> instantiate t b = instantiate u b).
  { intros b eq. apply (proj1 (@DLeafAlgebra.free tr E formed state [] _ _ I)).
    unfold answer in eq. injection eq as same. rewrite same.
    exact (ex_intro _ _ (proposition formed state _ [])). }
  intros [left right]. apply reconstruct;now apply test.
Qed.

Theorem two_answers t u :
  (arm t true = arm u true /\ arm t false = arm u false <-> t = u).
Proof.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
  split;[|intros ->;auto].
  intros [left right]. apply (proj1 (distinguish t u formed state)).
  split.
  - pose proof (answer_read t true) as r. rewrite left,answer_read in r. congruence.
  - pose proof (answer_read t false) as r. rewrite right,answer_read in r. congruence.
Qed.

Print Assumptions beta_tag.
Print Assumptions family_read.
Print Assumptions header_read.
Print Assumptions answer_read.
Print Assumptions term_read.
Print Assumptions route.
Print Assumptions active.
Print Assumptions dispatch.
Print Assumptions ambient.
Print Assumptions public.
Print Assumptions result_read.
Print Assumptions distinguish.
Print Assumptions two_answers.
