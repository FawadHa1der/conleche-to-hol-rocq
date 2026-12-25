(** The declaration pair has a certified model for every input tree.
    The result is definitionally equal to the original named application
    even when no fuel can rescue its public round limit. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping PatternConfluence
  EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows LabelledProgram CallReader ArrowReader ArrowMachine
  BottomWorld BottomView MotiveDeclHistory PrefixMatchBridge Spectrum Unbounded CollapseTest.
From Joint Require DLeafSimple BottomNormal.
From Relay Require GraphResult.
From Least Require Compute.
From Weave Require PairCert Iter.
From Weave Require Import Witness.
From Grove Require Inline Eval Admit SelectorPublic.
From Grove Require Import Forest.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation derives := (Arrows.typed (DLeafSimple.compatible bit)).

Definition answer E G p := VIsDefEq E 0 (telescope G)
  (PairCert.invoke (labelled B p)) (labelled B id) (A b).

Lemma state x : certifiable (Eval.table x).
Proof.
  apply (proj2 (PairCert.cert b op b Iter.pass (top x))).
  exact (conj Iter.inner (Admit.typed x)).
Qed.

Theorem identity x tr E G p :
  certified (Eval.table x) tr E -> derives G p b ->
  answer E G p /\ forall pat,VWHNF E 0 pat (telescope G) (labelled B id).
Proof.
  intros cert arg.
  pose proof (VEnvDeclsWF_to_VEnvWF (history cert)) as wf.
  pose proof (@PairCert.composed b op b Iter.pass (top x) tr E cert G p arg) as start.
  set (t:=PairCert.contract Iter.pass (top x) p) in *.
  assert (ty:derives G t b).
  { change (derives G (Arrows.app (Arrows.sub 0 Iter.pass (term x)) id) b).
    rewrite Inline.plug. apply Inline.contracted. }
  pose proof (@Compute.exact G t b ty [] [] _ (Compute.need G t)
    (@GraphResult.bindings G)) as run.
  rewrite Nat.leb_refl in run.
  pose proof (proj2 (Inline.contract G x p)) as output. fold t in output. rewrite output in run.
  destruct (@BottomNormal.preserves E wf (safe cert) 0 G t [] [] (ctx G) _ _
    (@GraphResult.bindings G) (ex_intro _ _ (VIsDefEq_refl_r start)) run)
    as (u&_&parsed&_&same&done).
  assert (readId:read [] (length G) (body id)=Some (labelled B id)) by reflexivity.
  rewrite readId in parsed. injection parsed as eq. change (labelled B id=labelled B u) in eq. unfold answer. rewrite eq.
  split;[exact (VDF_trans start (same _ (VIsDefEq_refl_r start)))|].
  intro pat. exact (proj2 (done pat)).
Qed.

Theorem reflects x tr E G p : certified (Eval.table x) tr E ->
  (answer E G p <-> derives G p b).
Proof.
  intros cert. split.
  - intro a. exact (proj1 (@PairCert.argument b op b Iter.pass (top x) tr E cert G p)
      (VIsDefEq_refl_l a)).
  - intro arg. exact (proj1 (@identity x tr E G p cert arg)).
Qed.

Theorem model x : exists tr E,certified (Eval.table x) tr E /\
  ~collapsed E /\ (forall U u,vlevel_wf U u -> (equal_selectors E U u <-> ceiling u=Some 0)) /\
  (forall G p,answer E G p <-> derives G p b).
Proof.
  destruct (state x) as (tr&E&cert).
  destruct (SelectorPublic.zero (VEnvDeclsWF_to_VEnvWF (history cert)) (safe cert))
    as [proper spec].
  exists tr,E. split;[assumption|]. split;[assumption|]. split;[assumption|].
  intros G p. exact (@reflects x tr E G p cert).
Qed.

Print Assumptions state.
Print Assumptions identity.
Print Assumptions reflects.
Print Assumptions model.
