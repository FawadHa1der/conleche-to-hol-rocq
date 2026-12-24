(** Public and raw equality for two independently chosen spines.
    Only the purely local pair needs the local quick-comparison cases.
    Unchecked conversion on two nonempty spines can see the outer
    result types even when a deep application is ill-typed. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
From Joint Require Import BottomWorld PrefixMatchAlias BottomView AtomCost BottomCost.
From Joint Require AtomView BottomProgram BottomAdmit BottomCompare BottomInfer
  BottomCheck BottomPublic CrossBase ReferenceInfer ReferencePublic.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream MotiveDeclHistory SpineInfer.
From LeanPort Require Import Primitives.
From Joint Require BottomEntry HorizonAdmit GateAdmit DLeafMachine AtomProof
  SpineType LimitGate BottomHistory.
From Joint Require BottomDecision BottomRawInfer CallEqualRaw CallEqualCost CallEqualSemantic.

Lemma supported env es t : core_supported env (term es t)=true.
Proof.
  induction es;[apply BottomRawInfer.support|assumption].
Qed.

Lemma known env g e es t : found env e ->
  CallEqualRaw.known env g (term (e::es) t) (cod e).
Proof.
  intros [s [v hit]].
  exact (@CallEqualRaw.call env (key e) s (dom e) (cod e) v g _ hit (supported env es t)).
Qed.

Theorem raw env g e es t d ds u f : found env e -> found env d ->
  defeq f env [] g (term (e::es) t) (term (d::ds) u)=
  CallEqualRaw.answer f (term (e::es) t) (term (d::ds) u) (cod e) (cod d).
Proof.
  intros l r. apply CallEqualRaw.left;[exact (@known env g e es t l)|exact (@known env g d ds u r)].
Qed.

Lemma observed env G es t : Forall (found env) es ->
  CallEqualCost.observed env (ctx G) (term es t) (cost es G t).
Proof.
  intro hits. destruct es as [|e es];[apply CallEqualCost.local|].
  split;[intro f;now apply SpineInfer.inference|].
  intros a ok. apply SpineType.success in ok as [-> _]. apply known. now inversion hits.
Qed.

Definition forecast G es t ds u :=
  match es,ds with
  | [],[] => BottomDecision.forecast G t u
  | _,_ => CallEqualCost.assess (term es t) (term ds u) (cost es G t) (cost ds G u)
  end.

Theorem public env G es t ds u f : Forall (found env) es -> Forall (found env) ds ->
  check_defeq f env [] (ctx G) (term es t) (term ds u)=
    CallEqualCost.response (forecast G es t ds u) f.
Proof.
  intros l r. destruct es as [|e es],ds as [|d ds];[exact (BottomDecision.public env G t u f)|..].
  all: unfold forecast;apply CallEqualCost.public;[now apply observed|now apply observed|].
  all: intros rec n miss;unfold core_quick;rewrite miss;try reflexivity.
  destruct t;reflexivity.
Qed.

Theorem timeout env G es t ds u f : Forall (found env) es -> Forall (found env) ds ->
  (check_defeq f env [] (ctx G) (term es t) (term ds u)=Decline OutOfFuel <->
   f<fst (forecast G es t ds u)).
Proof.
  intros l r. destruct es as [|e es],ds as [|d ds];[exact (BottomDecision.timeout env G t u f)|..].
  all: rewrite public by assumption;apply CallEqualCost.timeout.
Qed.

Section Certified.
Variables (env:environment) (tr:list VDecl) (E:VEnv).
Hypothesis state : certified env tr E.
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let inj := safe state.

Lemma describes G es t : Forall (found env) es ->
  CallEqualSemantic.describes E G (readback es t) (cost es G t).
Proof.
  intro hits. pose proof (@SpineType.lookup env tr E G es state hits) as all.
  split;[exact (@SpineType.recover E wf inj 0 G es t all)|].
  intro a. exact (@SpineType.sound E wf inj 0 G es t a all).
Qed.

Theorem equality G es t ds u f : Forall (found env) es -> Forall (found env) ds ->
  (check_defeq f env [] (ctx G) (term es t) (term ds u)=Accept tt <->
   fst (forecast G es t ds u)<=f /\ VIsDefEqU E 0 (telescope G) (readback es t) (readback ds u)).
Proof.
  intros l r.
  pose proof (@CallEqualSemantic.equivalent E wf inj G _ _ _ _
    (@describes G es t l) (@describes G ds u r)) as eq.
  destruct es as [|e es],ds as [|d ds];[exact (@BottomPublic.equality env E wf inj 0 G t u f)|..].
  all: rewrite public by assumption;unfold forecast;now rewrite CallEqualCost.accepted,eq.
Qed.

End Certified.

Print Assumptions supported.
Print Assumptions known.
Print Assumptions raw.
Print Assumptions observed.
Print Assumptions public.
Print Assumptions timeout.
Print Assumptions describes.
Print Assumptions equality.
