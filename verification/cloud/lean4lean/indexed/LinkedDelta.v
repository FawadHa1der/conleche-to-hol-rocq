(** Recover a concrete equation for each open head. The replacement
    code is checked through the history, never postulated as typed. *)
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

Lemma widen (t:tm Arrows.tree) : forall j k, j<=k -> Arrows.scoped j t -> Arrows.scoped k t.
Proof.
  induction t;intros j k le sc;cbn [Arrows.scoped] in *.
  - lia.
  - eapply IHt;[|exact sc]. lia.
  - destruct sc. split;[eapply IHt1|eapply IHt2];eassumption.
Qed.

Lemma closed_code a : ready a -> Arrows.scoped 0 (code a).
Proof.
  unfold ready,code. destruct (replacement a);intro h;[exact (@widen _ 0 1 (le_S _ _ (le_n _)) h)|].
  exact (Nat.lt_0_succ _).
Qed.

Lemma unfold_code env a : known env a -> opens a=true ->
  core_unfold env [] (EConst (name_of a) [])=Accept (Some (body (code a))).
Proof.
  intros [hit _] op. unfold core_unfold. cbn [core_spine].
  rewrite (@PolicyHead.get env _ _ _ _ hit []). unfold opens in op.
  destruct (kind a);try discriminate;reflexivity.
Qed.

Theorem equation env tr E a G :
  chunks env -> certified env tr E -> known env a -> opens a=true ->
  VIsDefEq E 0 G (VConst (name_of a) []) (labelled B (code a))
    (VForallE (A (dom (sig a))) (A (cod (sig a)))).
Proof.
  intros pieces state hit op.
  destruct (PrefixMatchDelta.delta pieces state (unfold_code hit op))
    as (ty & X & Y & T & infer_ty & rx & ry & rt & eq).
  specialize (infer_ty empty_context 1).
  assert (hdr:ty=header a).
  { change (infer 2 env [] empty_context (EConst (name_of a) [])=Accept ty) in infer_ty.
    destruct hit as [lookup _].
    apply PrefixMatchInst.infer_iff in infer_ty as [_ [d [get e]]].
    rewrite (@PolicyHead.get env _ _ _ _ lookup []) in get. injection get as <-.
    unfold stored in e. destruct (kind a);exact e. }
  subst ty. unfold header in rt.
  rewrite BottomAdmit.read_header in rt.
  rewrite (BottomAdmit.read_body (closed_code (proj2 hit))) in ry.
  change (Some (VConst (name_of a) [])=Some X) in rx.
  injection rx as <-. injection ry as <-. injection rt as <-. rewrite <-fork. exact (eq G).
Qed.

Print Assumptions widen.
Print Assumptions closed_code.
Print Assumptions unfold_code.
Print Assumptions equation.
