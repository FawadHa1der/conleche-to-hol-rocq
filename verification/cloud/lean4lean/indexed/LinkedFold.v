(** Match the executable control flow by a declarative equation.
    The result type need not be a tree. *)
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

From Joint Require Import LinkedBeta.

Definition seen w t := readback (map sig w) t.
Definition chosen z t :=
  match z with
  | input => labelled B t
  | restart s => labelled B s
  | stuck tail => seen tail t
  end.

Lemma retains env w : Forall (known env) w ->
  match target w with stuck tail => Forall (known env) tail | _=>True end.
Proof.
  induction 1 as [|a w hit all ih];[exact I|]. cbn [target].
  destruct (opens a);[destruct (replacement a);[exact I|exact ih]|now constructor].
Qed.

Section Linked.
Variables (env:environment) (tr:list VDecl) (E:VEnv) (G:list Arrows.tree).
Hypotheses (parts:chunks env) (state:certified env tr E).
Let wf:=VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj:=safe state.
Let ok:=valid wf 0 G.
Let g:=telescope G.

Lemma argument a w t Y : known env a ->
  VHasType E 0 g (seen (a::w) t) Y ->
  VHasType E 0 g (seen w t) (A (dom (sig a))).
Proof.
  intros hit ty. pose proof (@SpineType.lookup env tr E G _ state
    (signatures (Forall_cons a hit (Forall_nil _)))) as decl.
  apply Forall_inv in decl.
  apply (@SpineType.argument E wf inj 0 G (sig a) (map sig w) t decl).
  now exists Y.
Qed.

Lemma seed w t Y : Forall (known env) w ->
  VHasType E 0 g (seen w t) Y ->
  VExprWF E 0 g (labelled B t).
Proof.
  intro all. revert Y. induction all as [|a w hit all ih];intros Y ty.
  - now exists Y.
  - exact (ih _ (@argument a w t Y hit ty)).
Qed.

Theorem fold w t Y : Forall (known env) w ->
  VHasType E 0 g (seen w t) Y ->
  VIsDefEq E 0 g (seen w t) (chosen (target w) t) Y.
Proof.
  intro all. revert Y. induction all as [|a w hit all ih];intros Y ty;[exact ty|].
  cbn [target]. destruct (opens a) eqn:op;[|exact ty].
  pose proof (@argument a w t Y hit ty) as arg.
  pose proof (@LinkedBeta.step env tr E G parts state a (seen w t) Y hit op ty arg) as red.
  unfold result in red. destruct (replacement a);[exact red|].
  exact (VIsDefEq_trans_l wf inj ok red (ih _ arg)).
Qed.
End Linked.

Print Assumptions retains.
Print Assumptions argument.
Print Assumptions seed.
Print Assumptions fold.
