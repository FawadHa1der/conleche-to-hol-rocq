(** Obtain the concrete linking invariant from the public checker.
    Calls may interleave old imports and new declarations, in arbitrary
    order and with repetitions. Unrelated steps can be heterogeneous
    spines themselves. *)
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

Definition declaration_of a :=
  SpineRun.Build_step (name_of a) (kind a) [] (code a)
    (arr (dom (sig a)) (cod (sig a))).
Definition available env xs a :=
  ready a /\ (find_decl (name_of a) env=Some (stored a) \/ In (declaration_of a) xs).

Lemma fresh_put env i a : find_decl (SpineRun.label i) env=None ->
  find_decl (name_of a) env=Some (stored a) ->
  find_decl (name_of a) (SpineRun.put env i)=Some (stored a).
Proof.
  intros fresh old. unfold SpineRun.put,SpineAdmit.extend.
  cbn [find_decl]. assert (e:forall s n ps ty v,decl_name (entry s n ps ty v)=n)
    by (intros [];reflexivity). rewrite e.
  destruct (name_eqb (name_of a) (SpineRun.label i)) eqn:eq;[|exact old].
  apply name_eqb_eq in eq. congruence.
Qed.

Lemma self env a : find_decl (name_of a) (SpineRun.put env (declaration_of a))=Some (stored a).
Proof.
  destruct a as [e s o]. destruct s;cbn [SpineRun.put declaration_of SpineAdmit.extend
    SpineRun.label SpineRun.mode SpineRun.operators SpineRun.argument SpineRun.target
    find_decl entry kind decl_name];rewrite name_eqb_refl;reflexivity.
Qed.

Theorem import_call env xs f out a :
  SpineRun.linked env xs ->
  check_declarations f env (map SpineRun.request xs)=Accept out ->
  available env xs a -> known out a.
Proof.
  revert env. induction xs as [|i xs ih];intros env links ok [r h].
  - injection ok as <-. destruct h as [hit|[]]. now split.
  - destruct links as [val [hit rest]]. cbn [map check_declarations] in ok.
    destruct (admit f env (SpineRun.request i)) as [mid|why|err] eqn:put;[|discriminate|discriminate].
    apply (@SpineAdmit.admission env _ _ _ _ _ f mid hit val) in put
      as (_ & fresh & _ & _ & ->).
    apply (ih _ rest ok). split;[exact r|].
    destruct h as [old|[eq|later]].
    + left. now apply fresh_put.
    + subst i. left. apply self.
    + now right.
Qed.

Theorem links env xs f out w :
  SpineRun.linked env xs ->
  check_declarations f env (map SpineRun.request xs)=Accept out ->
  Forall (available env xs) w -> Forall (known out) w.
Proof.
  intros linked done. apply Forall_impl. intros a. exact (@import_call env xs f out a linked done).
Qed.

Print Assumptions fresh_put.
Print Assumptions self.
Print Assumptions import_call.
Print Assumptions links.
