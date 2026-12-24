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

Section History.
Variables (env:environment) (tr:list VDecl) (E:VEnv) (G:list Arrows.tree).
Hypotheses (parts:chunks env) (state:certified env tr E).
Let wf:=VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj:=safe state.
Let ok:=valid wf 0 G.
Let g:=telescope G.

Lemma constant n s T v : present env n s T v ->
  VHasType E 0 g (VConst n []) (A T).
Proof.
  intro hit. assert (one:infer 1 env [] empty_context (const n)=Accept (paint T))
    by exact (@ReferenceInfer.lookup env n s _ v 0 empty_context true hit).
  destruct (PrefixMatchInst.infer_constant (proj1 (proj2 (recover state))) one)
    as (x & X & rx & rt & typed).
  rewrite BottomAdmit.read_header in rt. cbn [const CallReader.read] in rx.
  injection rt as <-. injection rx as <-. exact (typed g).
Qed.

Lemma delta n s T v y : present env n s T v -> ReferenceWhnf.opens s=true ->
  CallReader.read [] 0 v=Some y -> VIsDefEq E 0 g (VConst n []) y (A T).
Proof.
  intros hit op read.
  assert (run:core_unfold env [] (const n)=Accept (Some v)).
  { unfold core_unfold. cbn [const core_spine]. rewrite (@PolicyHead.get env _ _ _ _ hit []).
    destruct s;try discriminate;reflexivity. }
  destruct (PrefixMatchDelta.delta parts state run)
    as (ty & X & Y & W & infer_ty & rx & ry & rt & eq).
  specialize (infer_ty empty_context 0).
  change (infer 1 env [] empty_context (const n)=Accept ty) in infer_ty.
  assert (one:infer 1 env [] empty_context (const n)=Accept (paint T))
    by exact (@ReferenceInfer.lookup env n s _ v 0 empty_context true hit).
  rewrite one in infer_ty. injection infer_ty as <-. rewrite BottomAdmit.read_header in rt.
  change (Some (VConst n [])=Some X) in rx.
  rewrite read in ry. injection rx as <-. injection ry as <-. injection rt as <-. exact (eq g).
Qed.

Lemma argument r x Y : installed env r ->
  VHasType E 0 g (VApp (VConst (label r) []) x) Y ->
  VHasType E 0 g x (A (dom (signature r))).
Proof.
  intros hit ty. pose proof (constant (found_head hit)) as op.
  destruct (VHasType_app_inv wf ok ty) as [D [R [fn arg]]].
  pose proof (VIsDefEq_uniqU wf inj ok op fn) as pi. unfold arrow in pi. rewrite fork in pi.
  destruct (proj1 (VIsDefEqU_forallE_inv wf inj ok pi)) as [u dom].
  exact (VDF_defeqDF (VDF_symm dom) arg).
Qed.
End History.

Print Assumptions constant.
Print Assumptions delta.
Print Assumptions argument.
