(** Terms read from the two-binder cell motives and the exact result
    of weak-head computation, including calls with a wrong index. *)
From Stdlib Require Import List Arith Bool.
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

Definition H i := VApp (B v) i.
Definition cell_type a z := VForallE a
  (VForallE (VForallE z (VSort VLZero)) (VApp (VBVar 0) (VBVar 1))).
Definition open_cell p := cell_type (H (VBVar p)) (H (VBVar (S p))).
Definition tag_cell b := cell_type (DecisionChurch.fibre b) (DecisionChurch.fibre b).
Fixpoint open_tree t p :=
  match t with
  | leaf => open_cell p
  | fork a b => VForallE (open_tree a p) (open_tree b (S p))
  end.
Fixpoint branch t b :=
  match t with
  | leaf => tag_cell b
  | fork x y => VForallE (branch x b) (branch y b)
  end.
Definition D t := VLam (LimitDecl.T v) (VLam (H (VBVar 0)) (open_tree (fork t t) 1)).
Definition header t b := branch (fork t t) b.
Definition answer t b := VLam (branch t b) (VBVar 0).
Definition term t k c j b :=
  spine v (D t) (answer t true) (answer t false) (written k c) (proof_term j b).

Lemma read_open t p :
  read [] (S p) (ty t atom p) = Some (open_tree t p).
Proof.
  revert p. induction t as [|a ia b ib];intro p.
  - unfold atom, cell, pi, ShapeBase.fibre, open_cell. cbn [ty read].
    rewrite (proj2 (Nat.ltb_lt p (S p)) (Nat.lt_succ_diag_r p)).
    rewrite (proj2 (Nat.ltb_lt (S p) (S (S p))) (Nat.lt_succ_diag_r (S p))). reflexivity.
  - cbn [ty read]. now rewrite ia,ib.
Qed.

Lemma read_branch t b p k :
  read [] k (ty t (fun _ => closed (tag_type b)) p) = Some (branch t b).
Proof.
  revert p k. induction t as [|a ia c ic];intros p k.
  - destruct b;reflexivity.
  - cbn [ty read]. now rewrite ia,ic.
Qed.

Lemma family_read t : read [] 0 (family t) = Some (D t).
Proof.
  unfold family, SwitchKey.lam. cbn [read]. now rewrite read_open.
Qed.

Lemma header_read t b : read [] 0 (statement t b) = Some (header t b).
Proof. apply read_branch. Qed.

Lemma answer_read t b : read [] 0 (arm t b) = Some (answer t b).
Proof. unfold arm, SwitchKey.lam, at_tag, fixed. cbn [read]. now rewrite read_branch. Qed.

Lemma term_read t k c j b :
  read [] 0 (DLeafBase.gate t k c j b) = Some (term t k c j b).
Proof.
  cbn [DLeafBase.gate TwinStep.call read].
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

Lemma leftmost t b d : branch t b = branch t d -> b = d.
Proof.
  induction t as [|x ix y iy].
  - destruct b,d;congruence || discriminate.
  - cbn [branch]. intro h. apply ix. now injection h.
Qed.

Theorem distinct t b d : answer t b = answer t d <-> b = d.
Proof.
  split;[|intros ->;reflexivity]. unfold answer. intro h. apply (@leftmost t b d). now injection h.
Qed.

Print Assumptions read_open.
Print Assumptions read_branch.
Print Assumptions family_read.
Print Assumptions header_read.
Print Assumptions answer_read.
Print Assumptions term_read.
Print Assumptions route.
Print Assumptions active.
Print Assumptions leftmost.
Print Assumptions distinct.
