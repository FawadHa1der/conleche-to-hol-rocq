(** Recover sibling entries from a certified declaration history.
    This includes every certified history containing Direct. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream RunHeadDelta RunHeadMachine
  RunHeadReflect TypedIotaBridge NestedCore NestedPlan PrefixMatchInst NestedStuck
  FamilyStream NestedLoop NestedActive NestedReflect.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import MixedLoop LimitDecl LimitGate TwinTyped TwinStep.
From Joint Require Reopen.
From Joint Require Import PrefixMatchAlias TwinCore.

Definition allowed ds := forall s,
  In (Singleton.recAt s (displayed s)) ds -> s = Direct.

Lemma present ds c : NoDup (map decl_name ds) -> In c ds ->
  find_decl (decl_name c) ds = Some c.
Proof.
  induction ds as [|x ds ih];[contradiction|].
  intros nd [<-|member];cbn [find_decl];[now rewrite name_eqb_refl|].
  inversion nd;subst. destruct (name_eqb _ _) eqn:eq;[|now apply ih].
  apply name_eqb_eq in eq. exfalso. apply H1. rewrite <-eq. now apply in_map.
Qed.

Lemma with_direct ds tr E : certified ds tr E ->
  find_decl (rec_name owner) ds = Some (Singleton.recAt Direct true) -> allowed ds.
Proof.
  intros state found s member.
  pose proof (present (no_shadow (proj1 (proj2 (recover state)))) member) as look.
  change (find_decl (rec_name owner) ds = Some (Singleton.recAt s (displayed s))) in look. rewrite found in look.
  destruct s;[discriminate|reflexivity|discriminate].
Qed.

Lemma from_block ds c : chunks ds -> In c ds ->
  inactive c \/ exists f, incl (issued f) ds /\ c = hd c (issued f).
Proof.
  induction 1 as [|f ds _ ih|ds s n ps ty e _ ih];intro member;[contradiction| |].
  - apply in_app_iff in member as [before|after].
    + assert (sub : incl (issued f) (issued f ++ ds)) by (apply incl_appl,incl_refl).
      destruct f as [s|].
      * destruct before as [<-|[<-|[<-|[]]]];[right;exists (single s);auto|left;exact I|left;exact I].
      * destruct before as [<-|[<-|[<-|[<-|[]]]]];try (left;exact I).
        right. exists PrefixMatchBridge.dual. auto.
    + destruct (ih after) as [a|(g & b & c')];[now left|].
      right. exists g. split;[now apply incl_appr|assumption].
  - destruct member as [<-|m];[left;destruct s;exact I|].
    destruct (ih m) as [a|(g & b & c')];[now left|].
    right. exists g. split;[now apply incl_tl|assumption].
Qed.

Theorem classify ds tr E n c : chunks ds -> certified ds tr E -> allowed ds ->
  find_decl n ds = Some c ->
  inactive c \/
  (n = rec_name owner /\ entries ds Direct /\ core_structure ds owner = false) \/
  (n = nameF /\ both ds).
Proof.
  intros formed state ok found.
  pose proof (no_shadow (proj1 (proj2 (recover state)))) as unique.
  destruct (lookup found) as [member ->].
  destruct (from_block formed member) as [a|[f [sub head]]];[now left|right].
  destruct f as [s|].
  - change (c = Singleton.recAt s (displayed s)) in head. subst c.
    specialize (ok s member). subst s. left. split;[reflexivity|]. split.
    + split;[exact found|]. exact (present unique (sub _ (or_intror (or_introl eq_refl)))).
    + assert (fam : find_decl owner ds = Some (family Direct))
        by exact (present unique (sub _ (or_intror (or_intror (or_introl eq_refl))))).
      unfold core_structure,core_inductive. now rewrite fam.
  - change (c = small) in head. subst c. right. split;[reflexivity|].
    constructor; [exact found| | |].
    + exact (present unique (sub _ (or_intror (or_introl eq_refl)))).
    + exact (present unique (sub _ (or_intror (or_intror (or_introl eq_refl))))).
    + assert (fam : find_decl nameB ds = Some indB)
        by exact (present unique (sub _ (or_intror (or_intror (or_intror (or_introl eq_refl)))))).
      unfold core_structure,core_inductive. now rewrite fam.
Qed.

Print Assumptions present.
Print Assumptions with_direct.
Print Assumptions from_block.
Print Assumptions classify.
