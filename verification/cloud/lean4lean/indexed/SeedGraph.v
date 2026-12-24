(** A finite presentation of linked terms. Sharing is allowed in
    the environment. The presentation follows stored bodies and
    operator aliases, and is thus restricted to finite expansions. *)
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

Inductive operator :=
  | direct (a:frame)
  | alias (e:edge) (s:style) (next:operator).
Definition signature r := match r with direct a=>sig a | alias e _ _=>e end.
Definition style_of r := match r with direct a=>kind a | alias _ s _=>s end.
Definition label r := key (signature r).
Definition arrow e := arr (dom e) (cod e).
Definition const n := EConst n [].
Definition rhs r :=
  match r with direct a=>body (code a) | alias _ _ v=>const (label v) end.
Definition present env n s T x :=
  find_decl n env=Some (entry s n [] (paint T) x).
Fixpoint installed env r :=
  match r with
  | direct a=>known env a
  | alias e s j=>present env (key e) s (arrow e) (const (label j)) /\ installed env j
  end.

Inductive source :=
  | seed (t:tm Arrows.tree)
  | named (n:name) (s:style) (T:Arrows.tree) (z:source)
  | call (r:operator) (z:source).
Fixpoint raw_term z :=
  match z with
  | seed t=>body t
  | named n _ _ _=>const n
  | call r u=>EApp (const (label r)) (raw_term u)
  end.
Fixpoint view z :=
  match z with
  | seed t=>labelled B t
  | named n _ _ _=>VConst n []
  | call r u=>VApp (VConst (label r) []) (view u)
  end.
Fixpoint linked env k z :=
  match z with
  | seed t=>Arrows.scoped k t
  | named n s T u=>present env n s T (raw_term u) /\ linked env 0 u
  | call r u=>installed env r /\ linked env k u
  end.

Lemma found_head env r : installed env r ->
  present env (label r) (style_of r) (arrow (signature r)) (rhs r).
Proof. destruct r;intros [hit _];exact hit. Qed.

Lemma supported env z : core_supported env (raw_term z)=true.
Proof. induction z;[apply BottomRawInfer.support|reflexivity|exact IHz]. Qed.

Lemma widen env z : forall k j,k<=j -> linked env k z -> linked env j z.
Proof.
  induction z;intros k j le good;[exact (@LinkedDelta.widen _ _ _ le good)|exact good|].
  split;[exact (proj1 good)|exact (IHz _ _ le (proj2 good))].
Qed.

Lemma reader env k z : linked env k z -> CallReader.read [] k (raw_term z)=Some (view z).
Proof.
  revert k. induction z;intros k good.
  - exact (emit_read (readable [] k) good).
  - reflexivity.
  - cbn [raw_term view const CallReader.read]. rewrite (IHz k (proj2 good)). reflexivity.
Qed.

Definition trap r z :=
  match z with
  | named _ _ _ _=>name_eqb (label r) core_reduce_bool_name || name_eqb (label r) core_reduce_nat_name
  | _=>false
  end.
Lemma hook r z :
  core_reduce_native (raw_term (call r z))=
  if trap r z then Decline UnsupportedExpression else Accept None.
Proof. destruct z as [t| |];[destruct t| |];reflexivity. Qed.

Print Assumptions found_head.
Print Assumptions supported.
Print Assumptions widen.
Print Assumptions reader.
Print Assumptions hook.
