(** Every leaf is itself a product. Distinguish a leaf from a
    fork by inverting one product, then comparing the fibre B(i)
    with the product at the root of the fork's left branch. *)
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
From Joint Require Import DLeafDecl DLeafExact.
From Joint Require DecisionRigid.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.
Let ctx : VCtxWF E 0 [] := I.

Lemma cell_not_branch U G t b d : VCtxWF E U G ->
  ~ VIsDefEqU E U G (DecisionChurch.fibre b) (branch t d).
Proof.
  intros cg eq. destruct t;exact (DecisionRigid.no_pi formed state cg eq).
Qed.

Theorem recover_tree U G t x b d : VCtxWF E U G ->
  VIsDefEqU E U G (branch t b) (branch x d) -> t = x.
Proof.
  revert G x. induction t as [|l il r ir];intros G [|a z] cg eq.
  - reflexivity.
  - destruct (proj1 (VIsDefEqU_forallE_inv wf inj cg eq)) as [u left].
    exfalso. exact (@cell_not_branch U G a b d cg (ex_intro _ _ left)).
  - destruct (proj1 (VIsDefEqU_forallE_inv wf inj cg (VIsDefEqU_symm eq))) as [u left].
    exfalso. exact (@cell_not_branch U G l d b cg (ex_intro _ _ left)).
  - destruct (VIsDefEqU_forallE_inv wf inj cg eq) as [[u left] [w right]].
    f_equal.
    + exact (il G a cg (ex_intro _ _ left)).
    + exact (ir _ z (vctx_cons cg (VIsDefEq_refl_l left)) (ex_intro _ _ right)).
Qed.

Theorem convert t x b d :
  VIsDefEqU E 0 [] (header t b) (header x d) <-> t = x /\ b = d.
Proof.
  split.
  - intro same. pose proof (@recover_tree 0 [] (fork t t) (fork x x) b d ctx same) as shapes.
    injection shapes as eq. subst x. split;[reflexivity|].
    exact (separate formed state same).
  - intros [<- <-]. exact (ex_intro _ _ (statement_prop formed state t b)).
Qed.

Theorem cross_type t x k c j b d :
  VHasType E 0 [] (term t k c j b) (header x d) <-> t = x /\ c = b /\ c = d.
Proof.
  split.
  - intro h. pose proof (proj1 (exact_wf formed state t k c j b) (ex_intro _ _ h)) as cb.
    subst c. pose proof (VIsDefEq_refl_l (reduce formed state t k b j)) as start.
    destruct (proj1 (convert t x b d) (VIsDefEq_uniqU wf inj ctx start h)). auto.
  - intros [<- ok]. apply (exact_type formed state). exact ok.
Qed.

Theorem cross_equal t x k c j b d :
  VIsDefEqU E 0 [] (term t k c j b) (answer x d) <-> t = x /\ c = b /\ c = d.
Proof.
  split.
  - intro h. apply (cross_type t x k c j b d).
    exact (VIsDefEq_refl_l (VIsDefEqU_of_r wf inj ctx h (intro_answer formed state x d))).
  - intros [<- ok]. apply (exact_equal formed state). exact ok.
Qed.

Theorem cross_answer t x b d :
  VIsDefEqU E 0 [] (answer t b) (answer x d) <-> t = x /\ b = d.
Proof.
  split.
  - intro h. apply (convert t x b d).
    exact (VIsDefEq_uniqU wf inj ctx (intro_answer formed state t b)
      (VIsDefEq_refl_l (VIsDefEqU_of_r wf inj ctx h (intro_answer formed state x d)))).
  - intros [<- <-]. exact (ex_intro _ _ (intro_answer formed state t b)).
Qed.

(** For two independently delayed calls, agreement of the two major
    choices is insufficient unless both written indices also agree. *)
Theorem compare_calls t x k c j b k' c' j' d :
  VIsDefEqU E 0 [] (term t k c j b) (term x k' c' j' d) <->
    t = x /\ c = b /\ c' = d /\ b = d.
Proof.
  split.
  - intros [A h].
    pose proof (proj1 (exact_wf formed state x k' c' j' d)
        (ex_intro _ _ (VIsDefEq_refl_r h))) as good. subst c'.
    pose proof (VIsDefEqU_of_r wf inj ctx (ex_intro _ _ h)
      (VIsDefEq_refl_l (reduce formed state x k' d j'))) as eq.
    destruct (proj1 (cross_type t x k c j b d) (VIsDefEq_refl_l eq))
      as [sh [cb cd]]. subst. auto.
  - intros [<- [-> [-> <-]]]. exists (header t b).
    exact (VDF_trans (reduce formed state t k b j)
      (VDF_symm (reduce formed state t k' b j'))).
Qed.
End History.

Print Assumptions cell_not_branch.
Print Assumptions recover_tree.
Print Assumptions convert.
Print Assumptions cross_type.
Print Assumptions cross_equal.
Print Assumptions cross_answer.
Print Assumptions compare_calls.
