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

From Joint Require Import SeedSharp.
From Joint Require AtomCost.

Lemma chunks_table b m : chunks (SeedInstall.table b m).
Proof. induction m;[apply constant_ok;apply nil_ok|now apply constant_ok]. Qed.
Lemma plain_table b m : total (SeedInstall.table b m)=0.
Proof. induction m;[reflexivity|exact IHm]. Qed.
Lemma raw_sites b m k : sites (raw_term (SeedOverlap.overlap b m k))=k.
Proof.
  unfold SeedOverlap.overlap. induction k;[destruct m;reflexivity|exact (f_equal S IHk)].
Qed.
Lemma typed_sites b m k : sites (raw_term (example b m k))=k.
Proof. unfold example. induction k;[reflexivity|exact (f_equal S IHk)]. Qed.
Definition witness b m k :=
  match k with 0=>SeedOverlap.bare b m | S _=>example b m k end.

Theorem typed_maximum b m k :
  let e:=SeedInstall.table b m in let z:=witness b m k in
  chunks e /\ certifiable e /\ length e=S m /\ calls e z=k /\
  linked e 0 z /\ (forall tr E,certified e tr E -> VExprWF E 0 [] (view z)) /\
  steps (cost false z)=Nat.max 1 k*S m.
Proof.
  intros e z. split;[apply chunks_table|]. split;[apply SeedInstall.certified_table|].
  split;[exact (proj2 (SeedInstall.size b m))|].
  split;[unfold calls,e,z;rewrite plain_table,Nat.add_0_r;destruct k;[exact (raw_sites b m 0)|apply typed_sites]|].
  unfold z,witness. destruct k as [|k].
  - pose proof (SeedOverlap.closed b m 0) as ok. split;[exact ok|]. split.
    + intros tr E state. exists (A (D (D b))).
      apply (@SeedCheck.sound e tr E state [] _ 0 _ ok). exact (f_equal snd (SeedOverlap.bare_header b m [])).
    + rewrite SeedOverlap.bare_cost. cbn [steps]. now rewrite Nat.mul_1_l.
  - split;[apply SeedInstall.closed|]. split.
    + intros tr E state. exists (A (D b)). exact (@SeedTowerType.semantic b m k tr E state).
    + unfold example. rewrite SeedTower.product. reflexivity.
Qed.
Theorem raw_maximum b m k :
  let e:=SeedInstall.table b m in let z:=SeedOverlap.overlap b m k in
  chunks e /\ certifiable e /\ length e=S m /\ calls e z=k /\
  linked e 0 z /\ steps (cost false z)=(k+1)*S m.
Proof.
  intros e z. split;[apply chunks_table|]. split;[apply SeedInstall.certified_table|].
  split;[exact (proj2 (SeedInstall.size b m))|].
  split;[unfold calls,e,z;rewrite plain_table,raw_sites;lia|].
  split;[apply SeedOverlap.closed|]. unfold z. rewrite SeedOverlap.count. nia.
Qed.

(** The two minima use one and the same table admitted at fuel two. *)
Theorem minima :
  let b:=leaf 0 in let e:=SeedInstall.table b 315 in
  let x:=SeedOverlap.overlap b 315 316 in let y:=example b 315 317 in
  check_declarations 2 [] (SeedInstall.inputs b 315)=Accept e /\ chunks e /\ certifiable e /\
  linked e 0 x /\ size e x=632 /\ gap e empty_context x /\
  linked e 0 y /\ size e y=633 /\ gap e empty_context y /\
  check 2 e [] empty_context (raw_term y) (paint (D b))=Accept tt.
Proof.
  intros b e x y. split;[exact (@SeedInstall.public b 315 2 (Nat.le_refl 2))|].
  split;[apply chunks_table|]. split;[apply SeedInstall.certified_table|].
  split;[apply SeedOverlap.closed|]. split.
  - unfold size,e,x. rewrite raw_sites,plain_table,(proj2 (SeedInstall.size b 315)). reflexivity.
  - split.
    + destruct (SeedOverlap.split_policy b [] empty_context) as [no yes]. split.
      * intros [f [u run]]. unfold e,x in run. rewrite no in run. discriminate.
      * exists (body (ident (D b))),3. exact (yes 3).
    + split;[apply SeedInstall.closed|]. split.
      * unfold size,e,y. rewrite typed_sites,plain_table,(proj2 (SeedInstall.size b 315)). reflexivity.
      * split;[|exact (SeedTowerType.checking b 315 316 2)].
        destruct (SeedSwitch.split_policy b [] empty_context) as [no yes]. split.
        -- intros [f [u run]]. unfold e,y in run. rewrite no in run. discriminate.
        -- exists (body (ident b)),3. exact (yes 3).
Qed.

Print Assumptions chunks_table.
Print Assumptions plain_table.
Print Assumptions raw_sites.
Print Assumptions typed_sites.
Print Assumptions typed_maximum.
Print Assumptions raw_maximum.
Print Assumptions minima.
