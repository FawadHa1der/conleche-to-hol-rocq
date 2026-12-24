(** One open call contracts definitionally in the history. The
    argument may itself be a global spine, not a local program. *)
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

Lemma ground a x d : vinst (A a) x d=A a.
Proof.
  induction d as [|d ih];[apply BottomWorld.fixed|].
  pose proof (vinst_vlift_succ (A a) x d) as eq.
  rewrite ih in eq. unfold vlift in eq. now rewrite stationary in eq.
Qed.

Lemma closed (t:tm Arrows.tree) x : forall d,Arrows.scoped d t ->
  vinst (labelled B t) x d=labelled B t.
Proof.
  induction t as [i|a t ih|t i u j];intros d sc.
  - cbn [labelled vinst]. unfold vinstVar. now rewrite (proj2 (Nat.ltb_lt _ _) sc).
  - change (VLam (vinst (A a) x d) (vinst (labelled B t) x (S d))=VLam (A a) (labelled B t)).
    now rewrite ground,(ih (S d) sc).
  - destruct sc as [s r]. cbn [labelled vinst]. now rewrite (i _ s),(j _ r).
Qed.

Definition result a x :=
  match replacement a with Some t=>labelled B t | None=>x end.
Lemma contract a x : ready a -> VParRed (VApp (labelled B (code a)) x) (result a x).
Proof.
  unfold ready,result,code. destruct (replacement a) as [t|];intro sc.
  - change (VParRed (VApp (VLam (A (dom (sig a))) (labelled B t)) x) (labelled B t)).
    pose proof (VPR_beta (A (dom (sig a))) (VParRed_refl (labelled B t)) (VParRed_refl x)) as red.
    unfold vinst0 in red. now rewrite (@closed t x 0 sc) in red.
  - pose proof (VPR_beta (A (dom (sig a))) (VParRed_refl (VBVar 0)) (VParRed_refl x)) as red.
    change (VParRed (VApp (labelled B (ident (dom (sig a)))) x) (vliftN 0 0 x)) in red. now rewrite vliftN_zero in red.
Qed.

Section Step.
Variables (env:environment) (tr:list VDecl) (E:VEnv) (G:list Arrows.tree).
Hypotheses (parts:chunks env) (state:certified env tr E).
Let wf:=VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj:=safe state.
Let ok:=valid wf 0 G.
Let g:=telescope G.

Theorem step a x Y : known env a -> opens a=true ->
  VHasType E 0 g (VApp (VConst (name_of a) []) x) Y ->
  VHasType E 0 g x (A (dom (sig a))) ->
  VIsDefEq E 0 g (VApp (VConst (name_of a) []) x) (result a x) Y.
Proof.
  intros hit op ty arg.
  pose proof (VDF_appDF (@equation env tr E a g parts state hit op) arg) as unfold_eq.
  pose proof (SafeBeta.safe_beta wf inj ok (@contract a x (proj2 hit))
    (VIsDefEq_refl_r unfold_eq)) as red.
  exact (VIsDefEq_trans_l wf inj ok ty (VIsDefEq_trans_l wf inj ok unfold_eq red)).
Qed.
End Step.

Print Assumptions ground.
Print Assumptions closed.
Print Assumptions contract.
Print Assumptions step.
