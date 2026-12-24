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

From Joint Require Import SeedTower.
From Joint Require SeedInstall SeedTowerType SeedSwitch PrefixMatch.

(** Count only global unary call sites in the submitted expression
    and each stored body. Local beta work belongs to a separate fuel. *)
Fixpoint sites t :=
  match t with EApp (EConst _ []) u=> S (sites u) | _=>0 end.
Definition weight d :=
  match decl_value d with Some t=>sites t | None=>0 end.
Fixpoint total ds :=
  match ds with []=>0 | d::tail=>weight d + total tail end.
Definition size env z := length env + (sites (raw_term z) + total env).

Fixpoint expansion z :=
  match z with
  | seed _=>[]
  | call _ u=>expansion u
  | named n s T u=>
    if ReferenceWhnf.opens s
    then entry s n [] (paint T) (raw_term u)::expansion u else []
  end.
Definition spent z := sites (raw_term z) + total (expansion z).
Lemma extra s n T u : ReferenceWhnf.opens s=true ->
  weight (entry s n [] (paint T) (raw_term u))=sites (raw_term u).
Proof. destruct s;intro op;try discriminate;reflexivity. Qed.
Lemma local_sites t : sites (body t)=0.
Proof. destruct t as [ | |t u];try reflexivity. destruct t;reflexivity. Qed.

Lemma different t n x : body t<>EApp (const n) x.
Proof. destruct t as [ | |t u];try discriminate. destruct t;discriminate. Qed.

Lemma canonical env k z : linked env k z ->
  forall j u,linked env j u -> raw_term z=raw_term u -> expansion z=expansion u.
Proof.
  induction z as [t|n s T z ih|r z ih] in k|-*;intros hit j [a|m o U u|w u] ok eq;
    cbn [raw_term] in eq;cbn [expansion];try reflexivity;try discriminate.
  - destruct t;discriminate.
  - exfalso. exact (@different _ _ _ eq).
  - destruct a;discriminate.
  - injection eq as <-.
    destruct hit as [x y],ok as [v p]. unfold present in *. rewrite x in v. injection v as decl.
    assert (same:s=o) by (destruct s,o;cbn [entry] in decl;congruence). subst o.
    destruct (ReferenceWhnf.opens s) eqn:active;[|reflexivity].
    rewrite decl. f_equal. exact (ih _ y _ _ p ltac:(destruct s;cbn [entry] in decl;try discriminate;congruence)).
  - exfalso. exact (@different _ _ _ (eq_sym eq)).
  - injection eq as _ same. exact (ih _ (proj2 hit) _ _ (proj2 ok) same).
Qed.

Lemma shorter env k z d : linked env k z -> In d (expansion z) ->
  In d env /\ exists u, linked env 0 u /\ decl_value d=Some (raw_term u) /\
    length (expansion u)<length (expansion z).
Proof.
  induction z as [t|n s T z ih|r z ih] in k|-*;intros hit mem.
  - contradiction.
  - cbn [expansion] in *. destruct (ReferenceWhnf.opens s) eqn:op;[|contradiction].
    destruct hit as [key sub]. destruct mem as [<-|later].
    + split;[exact (proj1 (PrefixMatch.lookup key))|].
      exists z. split;[assumption|]. split;[destruct s;try discriminate;reflexivity|].
      apply Nat.lt_succ_diag_r.
    + destruct (ih _ sub later) as [found [u [good [val lt]]]].
      split;[assumption|]. exists u. split;[assumption|]. split;[assumption|].
      exact (Nat.lt_lt_succ_r _ _ lt).
  - exact (ih _ (proj2 hit) mem).
Qed.

Theorem distinct env k z : linked env k z ->
  NoDup (expansion z) /\ incl (expansion z) env.
Proof.
  intro ok. split;[|intros d mem;exact (proj1 (shorter ok mem))].
  induction z as [t|n s T z ih|r z ih] in k,ok|-*;[constructor| |exact (ih k (proj2 ok))].
  cbn [expansion]. destruct (ReferenceWhnf.opens s) eqn:op;[|constructor].
  constructor;[|exact (ih _ (proj2 ok))]. intro cycle.
  destruct (shorter (proj2 ok) cycle) as [_ [u [good [val lt]]]].
  assert (eq:raw_term z=raw_term u) by (destruct s;try discriminate;now injection val).
  rewrite (@canonical env 0 z (proj2 ok) 0 u good eq) in lt. lia.
Qed.

Lemma together a b : total (a++b)=total a + total b.
Proof. induction a;[reflexivity|cbn [List.app total];lia]. Qed.

Lemma sum_bound a b : NoDup a -> incl a b -> total a<=total b.
Proof.
  intro nodup. induction nodup as [|d a fresh _ ih] in b|-*;intro sub;[apply Nat.le_0_l|].
  destruct (in_split d b (sub d (or_introl eq_refl))) as [l [r ->]].
  assert (inc:incl a (l++r)).
  { intros x hit. apply in_app_iff. specialize (sub x (or_intror hit)).
    apply in_app_iff in sub. destruct sub as [yes|[<-|yes]];auto. contradiction. }
  specialize (ih _ inc). rewrite together in ih|-*. cbn [total]. lia.
Qed.

Theorem limits env k z : linked env k z ->
  length (expansion z)<=length env /\ spent z<=sites (raw_term z)+total env.
Proof.
  intro hit. destruct (distinct hit) as [nd sub]. unfold spent.
  split;[exact (NoDup_incl_length nd sub)|apply Nat.add_le_mono_l;exact (sum_bound nd sub)].
Qed.

Print Assumptions extra.
Print Assumptions local_sites.
Print Assumptions different.
Print Assumptions canonical.
Print Assumptions shorter.
Print Assumptions distinct.
Print Assumptions together.
Print Assumptions sum_bound.
Print Assumptions limits.
