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

From Joint Require Import SeedFold.

From Joint Require Import SeedTyped.
From Joint Require SeedCheck SeedInfer.

From Joint Require Import SeedTower.
From Joint Require SeedInstall SeedTowerType SeedSwitch PrefixMatch.

From Joint Require Import SeedMeter SeedUniform.
From Joint Require SeedBudget DLeafSimple.

Section History.
Variables (env:environment) (tr:list VDecl) (E:VEnv).
Hypotheses (parts:chunks env) (state:certified env tr E).
Let wf:=VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj:=safe state.
Let ok:=valid wf 0 [].


Lemma same n s T v o U w : present env n s T v -> present env n o U w ->
  DLeafSimple.compatible bit T U.
Proof.
  intros left right. apply (proj1 (@rigid E wf inj 0 _ T U ok)).
  exact (VIsDefEq_uniqU wf inj ok (@constant env tr E [] state _ _ _ _ left)
    (@constant env tr E [] state _ _ _ _ right)).
Qed.

Lemma next e s j : installed env (alias e s j) -> ReferenceWhnf.opens s=true ->
  DLeafSimple.compatible bit (arrow (signature j)) (arrow e).
Proof.
  intros hit op. apply (proj1 (@rigid E wf inj 0 _ _ _ ok)).
  pose proof (@delta env tr E [] parts state (key e) s _ _ (VConst (label j) [])
    (proj1 hit) op eq_refl) as red.
  exact (VIsDefEq_uniqU wf inj ok (@constant env tr E [] state _ _ _ _ (found_head (proj2 hit)))
    (VIsDefEq_refl_r red)).
Qed.

Lemma head r n s T v : installed env r -> present env n s T v -> label r=n ->
  ReferenceWhnf.opens (style_of r)=true ->
  DLeafSimple.compatible bit T (arrow (signature r)) /\ (forall x y,v<>EApp x y).
Proof.
  intros inst hit <- op. split;[exact (same hit (found_head inst))|].
  pose proof (proj2 (SeedBudget.same (found_head inst) hit) op) as val.
  rewrite <-val. destruct r as [a|];[unfold rhs,code;destruct (replacement a)|];discriminate.
Qed.

Lemma member r n s T v : installed env r -> present env n s T v ->
  In n (SeedBudget.names r) ->
  DLeafSimple.compatible bit T (arrow (signature r)) /\ (forall x y,v<>EApp x y).
Proof.
  intros inst hit. induction r as [a|e b j ih];rewrite SeedBudget.unfold_names;
    destruct (ReferenceWhnf.opens _) eqn:op;try contradiction;intros [eq|sub].
  - exact (head inst hit eq op).
  - contradiction.
  - exact (head inst hit eq op).
  - destruct (ih (proj2 inst) sub) as [inner free].
    pose proof (@next e b j inst op) as same'.
    split;[|exact free]. unfold DLeafSimple.compatible in *. exact (eq_trans inner same').
Qed.

Theorem cover r : installed env r -> length (SeedBudget.names r)=length env ->
  uniform env (dom (signature r)) (cod (signature r)).
Proof.
  intros inst len n s T v hit. apply (@member r n s T v inst hit).
  destruct (SeedBudget.distinct inst) as [nd sub].
  assert (le:length (map decl_name env)<=length (SeedBudget.names r)) by (rewrite length_map;lia).
  apply (NoDup_length_incl nd le sub).
  destruct (PrefixMatch.lookup hit) as [mem eq]. rewrite eq. now apply in_map.
Qed.
End History.

Print Assumptions same.
Print Assumptions next.
Print Assumptions head.
Print Assumptions member.
Print Assumptions cover.
