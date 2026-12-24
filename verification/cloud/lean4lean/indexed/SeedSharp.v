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

From Joint Require SeedCover.

From Joint Require Import SeedInner.

From Joint Require SeedDisjoint SeedLast SeedProduct SeedUnion SeedOverlap.

Definition calls env z := sites (raw_term z)+total env.

(** An exact worst-case bound in terms of declarations and global
    call sites only. All local computation costs zero delta steps. *)
Theorem typed env tr E G z Y :
  chunks env -> certified env tr E -> linked env (length G) z ->
  VHasType E 0 (telescope G) (view z) Y ->
  forall p,steps (cost p z)<=Nat.max 1 (calls env z)*length env.
Proof.
  intros parts state ok ty p. destruct (limits ok) as [len work].
  destruct (inner z) as [r|] eqn:last.
  - pose proof (@SeedDisjoint.separate env tr E G parts state z r _ _ ok last ty) as sep.
    pose proof (SeedUnion.disjoint ok (last_hit ok last) sep).
    pose proof (@SeedLast.last_cost env _ z r p ok last).
    unfold calls. nia.
  - pose proof (@SeedLast.empty_cost env _ z p ok last). nia.
Qed.

Definition gap env g z :=
  (~exists f y,whnf f env [] g (raw_term z)=Accept y) /\
  exists y,returns EagerReduction env [] g z y.

Theorem necessary env g k z :
  slots g k -> linked env k z -> gap env g z ->
  normal_whnf_rounds<=steps (cost false z).
Proof.
  intros sg ok [no [y eager]]. apply Nat.nlt_ge. intro room. apply no.
  apply (@SeedImage.exact EagerReduction env [] g k z y sg ok) in eager as [_ out].
  assert (hit:returns NormalReduction env [] g z y).
  { apply (@SeedImage.exact NormalReduction env [] g k z y sg ok). exact (conj room out). }
  apply SeedTyped.normal in hit as [f yes]. now exists f,y.
Qed.

Theorem raw_minimum env g k z :
  slots g k -> linked env k z -> gap env g z -> 632<=size env z.
Proof.
  intros sg ok split.
  pose proof (Nat.le_trans _ _ _ (necessary sg ok split) (SeedProduct.product ok false)) as cap.
  pose proof (@minimum_size _ _ cap). unfold size. lia.
Qed.

Theorem typed_minimum env tr E G z Y :
  chunks env -> certified env tr E -> linked env (length G) z ->
  VHasType E 0 (telescope G) (view z) Y -> gap env (ctx G) z ->
  633<=size env z.
Proof.
  intros parts state ok ty split.
  pose proof (Nat.le_trans _ _ _ (necessary (@bindings G) ok split)
    (@typed env tr E G z Y parts state ok ty false)) as cap.
  unfold size. fold (calls env z). destruct (calls env z) as [|k].
  - rewrite Nat.mul_1_l in cap. apply Nat.le_trans with normal_whnf_rounds;
      [apply Nat.leb_le;vm_compute;reflexivity|now rewrite Nat.add_0_r].
  - rewrite Nat.max_r in cap by lia. rewrite Nat.add_comm. exact (@minimum_size _ _ cap).
Qed.

Print Assumptions typed.
Print Assumptions necessary.
Print Assumptions raw_minimum.
Print Assumptions typed_minimum.
