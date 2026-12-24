(** Two different lambda results of the same type. The index can
    cost arbitrarily more than public normalization of the whole call.
    Either constructor is admissible in the declarative typing judgment
    exactly when the independently computed index agrees. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream GenericRank LimitDecl LimitHistory LimitDependent
  LimitGate LimitTelescope TwinTyped TwinHead TwinStep TwinCore BodyChecks
  Arrows WeakHead LabelledProgram ReadSubBeta JointPatterns JointNormal JointRest
  SwitchKey SwitchTree SwitchImage SwitchTyping DecisionPaint DecisionCost
  DecisionTree DecisionActive DecisionTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import NestedCore DecisionTyping DecisionIndex.
From Joint Require Import SyncTyping.
From Joint Require Import StratChain DecisionExamples DecisionChurch SyncRuntime SyncSample.
From Joint Require SwitchControl DecisionCanonical.

Definition fn := Arrows.lam (Arrows.leaf 2) (var 0).
Definition alt := Arrows.lam (Arrows.leaf 2) (app fn (var 0)).
Definition left := bundle (program_at fn).
Definition right := bundle (program_at alt).
Definition output b := compile p (side b left right).
Definition view b := side b SwitchControl.fn
  (VLam strat_bottom (VApp SwitchControl.fn (VBVar 0))).
Definition call k c j b :=
  SyncTyping.gate (index k c) (major j b) (output true) (output false).

Lemma scope b : valid 0 (side b left right).
Proof. destruct b;cbn;intuition lia. Qed.

Lemma read_output b : read [] 0 (output b) = Some (view b).
Proof. destruct b;reflexivity. Qed.

Lemma output_type E b : VHasType E 0 [] (view b) goal.
Proof.
  destruct b;[apply SwitchControl.identity|].
  pose proof (SwitchControl.identity E 0 [strat_bottom]) as id.
  exact (VHasType_lam (strat_bottom_typed E 0 [])
    (VHasType_app id (@VDF_bvar E 0 _ _ _ (VLookupZero strat_bottom [])))).
Qed.

Lemma branch_clock j b : clock p (guard j b) (flag b) (S j).
Proof.
  split;[apply guard_ends|]. intros ps g k.
  pose proof (major_cost j b ps g k) as eq. destruct b;exact eq.
Qed.

Lemma chooses b : answer (flag b) = Some b.
Proof. destruct b;reflexivity. Qed.

Theorem cost k c j b f :
  whnf f ds [] empty_context (call k c j b) = timed (3+j) f (output b).
Proof.
  pose proof (@SyncRuntime.public [] empty_context 0 p q (guard j b) (flag b)
    (S j) b left right DecisionExamples.context readable (scope true) (scope false)
    (branch_clock j b) (chooses b) _ _ f (index_read k c)) as eq.
  rewrite (DecisionTree.public DecisionExamples.context readable (scope b)) in eq.
  unfold timed. rewrite (Nat.add_succ_comm 2 j).
  etransitivity;[exact eq|]. destruct (Nat.leb_spec (2+S j) f);[|reflexivity].
  destruct (f-2) as [|n] eqn:m;[lia|]. destruct b;reflexivity.
Qed.

Definition image k c j b := SyncTyping.node (written k c) (proof_term j b)
  (view true) (view false).

Lemma reading k c j b : read [] 0 (call k c j b) = Some (image k c j b).
Proof.
  exact (SyncTyping.reading (index_read k c) (major_read j b) (read_output true) (read_output false)).
Qed.

Section Checked.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).

Theorem iff_index k c j b : VExprWF E 0 [] (image k c j b) <-> b = c.
Proof.
  destruct (@raw_agreement tr E 0 [] 0 _ _ _ _ _ _ _ _ b c formed state
     (index_read k c) (major_read j b) (read_output true) (read_output false)
     (index_path k c) (major_path j b)) as [X [rx test]].
  change (read [] 0 (call k c j b) = Some X) in rx. rewrite reading in rx. injection rx as <-.
  rewrite test. split;[intros (_ & _ & eq & _);exact eq|]. intro eq.
  exact (conj (ex_intro _ _ (index_typed state k c))
    (conj (ex_intro _ _ (major_typed formed state j b))
      (conj eq (conj (output_type E true) (output_type E false))))).
Qed.

Theorem active k j b :
  VWHRedS E 0 (rules ds) [] (image k b j b) (view b) /\ VWHNF E 0 (rules ds) [] (view b).
Proof.
  pose proof (proj2 (iff_index k b j b) eq_refl) as wf.
  apply (proj1 (@SyncRuntime.active tr E 0 [] [] empty_context 0 p q (guard j b)
    (flag b) (S j) b left right _ _ _ (view b) formed state I DecisionExamples.context
    readable (scope true) (scope false) (branch_clock j b) (chooses b)
    (index_read k b) (reading k b j b) wf)).
  exists (3+j),(output b). split;[|apply read_output].
  change (whnf (3+j) ds [] empty_context (call k b j b) = Accept (output b)).
  rewrite cost. unfold timed. now rewrite Nat.leb_refl.
Qed.

Theorem separates k j :
  view true <> view false /\
  (forall b, VExprWF E 0 [] (image k b j b) /\ ~VExprWF E 0 [] (image k (negb b) j b)) /\
  (forall b f, whnf f ds [] empty_context (call k b j b) =
               whnf f ds [] empty_context (call k (negb b) j b)).
Proof.
  split;[discriminate|]. split.
  - intro b. rewrite !iff_index. destruct b;cbn;split;congruence.
  - intros b f. now rewrite !cost.
Qed.
End Checked.

Print Assumptions scope.
Print Assumptions read_output.
Print Assumptions output_type.
Print Assumptions branch_clock.
Print Assumptions chooses.
Print Assumptions cost.
Print Assumptions reading.
Print Assumptions iff_index.
Print Assumptions active.
Print Assumptions separates.
