From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine BottomWorld PrefixMatchAlias BottomView BottomSelf.
From Joint Require ReferenceWhnf BottomRawInfer ExecutableIota Reopen Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require PolicyHead PolicyCore.
From Joint Require Import SpineInfer.

From Joint Require PolicyLocal.
Local Abbreviation go := PolicyLocal.step.

From Joint Require Import PolicyLink.

From Joint Require Import PolicyRounds.

From Joint Require Import PolicyImage.

From Joint Require Import PrefixMatchBridge MotiveDeclHistory.
From Joint Require SpineRun SpineAdmit SpineType BottomCheck PolicyTrace.

From Joint Require Import PolicyHistory.

From Joint Require Import PrefixMatchStream PolicyPublic.
From Joint Require PrefixMatchDelta BottomAdmit BottomNormal BottomProgram
  DLeafMachine DLeafRealize SafeBeta.

From Joint Require Import LinkedDelta.

From Joint Require LinkedBeta LinkedFold LinkedTrace.

From Joint Require Import SeedGraph.

From Joint Require Import SeedCost.

From Joint Require Import SeedStep.

From Joint Require Import SeedRounds.

From Joint Require Import SeedImage.
From Joint Require ReferenceInfer ReferencePublic.

From Joint Require Import SeedDelta.

Section History.
Variables (env:environment) (tr:list VDecl) (E:VEnv) (G:list Arrows.tree).
Hypotheses (parts:chunks env) (state:certified env tr E).
Let wf:=VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj:=safe state.
Let ok:=valid wf 0 G.
Let g:=telescope G.

Definition choice x Y t :=
  match t with
  | evaluate _ u=>VIsDefEq E 0 g x (labelled B u) Y
  | sealed v=>VIsDefEq E 0 g x (view v) Y
  | unsupported=>True
  end.

Lemma prepend x y Y t : VIsDefEq E 0 g x y Y ->
  choice y Y t -> choice x Y t.
Proof.
  destruct t;cbn [choice];intros a b;[| |exact I];exact (VIsDefEq_trans_l wf inj ok a b).
Qed.

Lemma through_alias e s j x Y :
  installed env (alias e s j) -> ReferenceWhnf.opens s=true ->
  VHasType E 0 g (VApp (VConst (key e) []) x) Y ->
  VIsDefEq E 0 g (VApp (VConst (key e) []) x) (VApp (VConst (label j) []) x) Y.
Proof.
  intros hit op ty.
  pose proof (@delta env tr E G parts state (key e) s _ _ (VConst (label j) [])
    (proj1 hit) op eq_refl) as red.
  unfold arrow in red. rewrite fork in red.
  pose proof (@argument env tr E G state _ _ _ hit ty) as arg.
  exact (VIsDefEq_trans_l wf inj ok ty (VDF_appDF red arg)).
Qed.

Theorem fold z : linked env (length G) z ->
  forall p Y,VHasType E 0 g (view z) Y -> choice (view z) Y (stop (cost p z)).
Proof.
  induction z as [t|n s T z ih|r z ih];intros hit p Y ty;cbn [cost].
  - exact ty.
  - destruct (ReferenceWhnf.opens s) eqn:op;[|exact ty].
    pose proof (@delta env tr E G parts state n s T _ _ (proj1 hit) op
      (reader (proj2 hit))) as red.
    pose proof (VIsDefEq_trans_l wf inj ok ty red) as eq.
    apply (prepend eq). apply ih;[|exact (VIsDefEq_refl_r eq)].
    exact (@SeedGraph.widen _ _ 0 _ (Nat.le_0_l _) (proj2 hit)).
  - induction r as [a|e s j next] in hit,ty,p|-*;cbn [scan];unfold apply_head;
      destruct (trap _ _);[exact I| |exact I|];
      destruct (ReferenceWhnf.opens _) eqn:op;try exact ty;cbn [enter stop].
    + pose proof (@argument env tr E G state _ _ _ (proj1 hit) ty) as arg.
      pose proof (@LinkedBeta.step env tr E G parts state a _ _ (proj1 hit) op ty arg) as red.
      unfold direct_next. unfold LinkedBeta.result in red. destruct (replacement a);[exact red|].
      apply (prepend red). exact (ih (proj2 hit) true _ (VIsDefEq_refl_r red)).
    + pose proof (@through_alias e s j (view z) Y (proj1 hit) op ty) as red.
      apply (prepend red). exact (next (conj (proj2 (proj1 hit)) (proj2 hit)) false (VIsDefEq_refl_r red)).
Qed.
End History.

Print Assumptions prepend.
Print Assumptions through_alias.
Print Assumptions fold.
