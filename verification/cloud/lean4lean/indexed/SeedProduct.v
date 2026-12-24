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

Definition width env m := forall r,installed env r -> length (SeedBudget.names r)<=m.

Lemma bound env m k z : width env m -> linked env k z ->
  forall p,steps (cost p z)<=spent z*m + length (expansion z).
Proof.
  intros cap. induction z as [t|n s T z ih|r z ih] in k|-*;intros hit p.
  - apply Nat.le_0_l.
  - specialize (ih _ (proj2 hit) false). unfold spent in *.
    cbn [cost expansion raw_term sites const]. destruct (ReferenceWhnf.opens s) eqn:op;
      [|apply Nat.le_0_l]. cbn [total length enter steps]. rewrite extra by assumption. lia.
  - specialize (ih _ (proj2 hit) true).
    pose proof (@SeedBudget.count env p r z (cost true z) (proj1 hit)) as cover.
    pose proof (cap _ (proj1 hit)). unfold spent in *. cbn [cost expansion raw_term sites const Nat.add Nat.mul]. lia.
Qed.

Theorem product env k z : linked env k z -> forall p,
  steps (cost p z)<=(sites (raw_term z)+total env+1)*length env.
Proof.
  intros hit p. destruct (limits hit) as [len s].
  pose proof (@bound env (length env) k z (@SeedBudget.fits env) hit p).
  rewrite Nat.mul_add_distr_r. nia.
Qed.

Lemma untouched z : ~touches z -> expansion z=[].
Proof.
  induction z;cbn [touches expansion];auto.
  destruct (ReferenceWhnf.opens s);auto. tauto.
Qed.

Lemma no_site env k z a b :
  uniform env a b -> linked env k z -> (forall x y,raw_term z<>EApp x y) -> spent z=0.
Proof.
  intros uni. induction z as [t|n s T z ih|r z ih] in k|-*;intros hit no;unfold spent.
  - cbn [raw_term expansion]. rewrite local_sites. reflexivity.
  - cbn [raw_term sites const expansion]. destruct (ReferenceWhnf.opens s) eqn:op;[|reflexivity].
    cbn [total]. rewrite extra by assumption.
    exact (ih _ (proj2 hit) (proj2 (uni _ _ _ _ (proj1 hit)))).
  - exfalso. exact (no _ _ eq_refl).
Qed.

Lemma simple env tr E G z Y a b : certified env tr E -> uniform env a b ->
  linked env (length G) z -> VHasType E 0 (telescope G) (view z) Y ->
  spent z=0 \/ expansion z=[].
Proof.
  intros state uni hit ty. destruct z as [t|n s T z|r z];[now right| |].
  - left. apply (@no_site env _ _ a b uni hit). discriminate.
  - right. apply untouched. exact (@avoid env tr E G a b r z Y state uni hit ty).
Qed.

Print Assumptions bound.
Print Assumptions product.
Print Assumptions untouched.
Print Assumptions no_site.
Print Assumptions simple.
