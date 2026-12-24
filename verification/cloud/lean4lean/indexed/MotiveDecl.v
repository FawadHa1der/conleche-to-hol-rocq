(** Semantic readings and active evaluation for the motive returning
    B(i) -> B(i). The two possible normal forms are distinct. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitHistory LimitDependent
  LimitGate LimitTelescope TwinTyped TwinHead TwinStep TwinCore BodyChecks
  Arrows WeakHead LabelledProgram ReadSubBeta JointPatterns JointNormal JointRest
  SwitchKey SwitchTyping DecisionPaint DecisionCost DecisionTree DecisionActive
  DecisionTrace NestedCore JointRoute DecisionTyping DecisionIndex SyncTyping
  JointPublic DecisionChurch SyncSample Motive.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition H i := VApp (B v) i.
Definition D := VLam (LimitDecl.T v) (VLam (H (VBVar 0))
  (VForallE (H (VBVar 1)) (H (VBVar 2)))).
Definition header b := VForallE (DecisionChurch.fibre b) (DecisionChurch.fibre b).
Definition answer b := VLam (DecisionChurch.fibre b) (VBVar 0).
Definition term k c j b := spine v D (answer true) (answer false) (written k c) (proof_term j b).

Lemma header_read b : read [] 0 (statement b) = Some (header b).
Proof. destruct b;reflexivity. Qed.

Lemma answer_read b : read [] 0 (arm b) = Some (answer b).
Proof. destruct b;reflexivity. Qed.

Lemma term_read k c j b : read [] 0 (Motive.gate k c j b) = Some (term k c j b).
Proof. cbn [Motive.gate TwinStep.call read]. now rewrite index_read,major_read. Qed.

Lemma index_reduces k c : path ds (written k c) (TwinTyped.tag c v).
Proof.
  destruct (@raw_reads [] 0 venv_empty 0 [] (rules ds) _ _ (index_path k c)
    (written k c) (index_read k c)) as [Y [ry link]].
  assert (Y = TwinTyped.tag c v) by (destruct c;injection ry;auto).
  subst Y. exact (proj1 (paths _ _ _ _ _ _) link).
Qed.

Lemma major_reduces j b : path ds (proof_term j b) (atom b [v]).
Proof.
  destruct (@raw_reads [] 0 venv_empty 0 [] (rules ds) _ _ (major_path j b)
    (proof_term j b) (major_read j b)) as [Y [ry link]].
  assert (Y = atom b [v]) by (destruct b;injection ry;auto).
  subst Y. exact (proj1 (paths _ _ _ _ _ _) link).
Qed.

Lemma route k c j b : path ds (term k c j b) (answer b).
Proof.
  replace (answer b) with (side b (answer true) (answer false)) by (destruct b;reflexivity).
  refine (VRTC_tail _ (second [v] D (answer true) (answer false) (written k c) b [v] twin)).
  exact (JointRest.forced (twin_demand _ _ _ _ _ twin) (major_reduces j b)).
Qed.

Theorem active E U G k c j b Z :
  (VWHRedS E U (rules ds) G (term k c j b) Z /\ VWHNF E U (rules ds) G Z
    <-> Z = answer b).
Proof.
  rewrite paths,normal.
  assert (stop : still ds (answer b)) by (intros z step;inversion step).
  split.
  - intros [p nf]. exact (unique_end (route k c j b) stop p nf).
  - intros ->. exact (conj (route k c j b) stop).
Qed.

Theorem distinct b d : answer b = answer d <-> b = d.
Proof. destruct b,d;split;try reflexivity;discriminate. Qed.

Print Assumptions header_read.
Print Assumptions answer_read.
Print Assumptions term_read.
Print Assumptions index_reduces.
Print Assumptions major_reduces.
Print Assumptions route.
Print Assumptions active.
Print Assumptions distinct.
