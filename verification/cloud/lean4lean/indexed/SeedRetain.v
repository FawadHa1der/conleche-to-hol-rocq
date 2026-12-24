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

From Joint Require SeedEqual SeedBatch SeedAdmit.

(** Fresh additions preserve earlier lookup evidence, including
    dependencies that public inference never consults. *)
Definition inclusion (e f:environment) :=
  forall n d,find_decl n e=Some d -> find_decl n f=Some d.

Lemma install e f r : inclusion e f -> installed e r -> installed f r.
Proof.
  intro inc. induction r as [a|b s j ih];intros [hit rest];split.
  - apply inc. exact hit.
  - exact rest.
  - apply inc. exact hit.
  - now apply ih.
Qed.
Lemma retain e f k z : inclusion e f -> linked e k z -> linked f k z.
Proof.
  intro inc. induction z as [t|n s T z ih|r z ih] in k|-*;[exact (fun x=>x)| |];
    intros [hit sub];split;try (apply ih;exact sub).
  - apply inc. exact hit.
  - exact (install inc hit).
Qed.

Definition reference i :=
  named (SeedBatch.label i) (SeedBatch.mode i) (SeedBatch.target i) (SeedBatch.argument i).
Definition recorded e i := linked e 0 (reference i) /\ SeedAdmit.fits (SeedBatch.argument i) (SeedBatch.target i).

Lemma push e i : find_decl (SeedBatch.label i) e=None ->
  inclusion e (SeedBatch.put e i).
Proof.
  intros fresh n d got. unfold SeedBatch.put,SeedAdmit.extend. cbn [find_decl].
  assert (eq:forall s m ps T x, decl_name (entry s m ps T x)=m) by (intros [];reflexivity).
  rewrite eq. destruct (name_eqb n (SeedBatch.label i)) eqn:yes;[|exact got].
  apply name_eqb_eq in yes. congruence.
Qed.

Lemma self e i : SeedBatch.present e i -> SeedAdmit.fits (SeedBatch.argument i) (SeedBatch.target i) ->
  inclusion e (SeedBatch.put e i) -> recorded (SeedBatch.put e i) i.
Proof.
  intros ok fit inc. split;[|exact fit]. split;[|exact (retain inc ok)].
  unfold present,SeedBatch.put,SeedAdmit.extend. cbn [find_decl].
  destruct (SeedBatch.mode i);cbn [decl_name entry];rewrite name_eqb_refl;reflexivity.
Qed.

Theorem accepted e xs f out : SeedBatch.linked e xs ->
  check_declarations f e (map SeedBatch.request xs)=Accept out ->
  inclusion e out /\ Forall (recorded out) xs /\ (chunks e -> chunks out).
Proof.
  induction xs as [|i xs ih] in e|-*;intros links run.
  - injection run as <-. split;[intros n d get;exact get|]. split;[constructor|auto].
  - destruct links as [val [ok rest]]. cbn [check_declarations map] in run.
    destruct (admit f e (SeedBatch.request i)) as [next| |] eqn:ad in run;try discriminate.
    apply (@SeedAdmit.admission e _ _ _ _ f _ ok val) in ad as (_ & fresh & fits & _ & ->).
    destruct (ih _ rest run) as [inc [all good]].
    pose proof (@push e i fresh) as add. split;[intros n d get;apply inc;now apply add|].
    split;[|intro part;apply good;now apply constant_ok].
    constructor;[|exact all]. destruct (@self e i ok fits add) as [link fit].
    exact (conj (retain inc link) fit).
Qed.

Print Assumptions install.
Print Assumptions retain.
Print Assumptions push.
Print Assumptions self.
Print Assumptions accepted.
