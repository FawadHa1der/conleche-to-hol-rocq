(** Recover the exact boundary of a generated inductive block from a
    successful scan. No condition on the old environment is needed. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel EnvDeclTheory Inductive.
From Joint Require Import Generated PrefixMatchRead PrefixMatchDelta.
From Joint Require IndexedProject HiddenProject SingletonStep LimitProject.
From FibreCheck Require Import Counts.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma one_motive count check iota f c b v r :
  decl_kind_of f = DRecursor r ->
  IndexedProject.project_with count check iota [f;c;b] = Some v ->
  rec_num_motives r = 1.
Proof.
  intros k. unfold IndexedProject.project_with. rewrite k.
  destruct r as [ns p i m n rules K unsafe].
  destruct m as [|[|m]]; [|reflexivity|]; intro h;
    repeat lazymatch type of h with
    | context [match ?x with _ => _ end] => destruct x; try discriminate
    end.
Qed.

Lemma three f c b v r :
  decl_kind_of f = DRecursor r ->
  SingletonStep.project_block [f;c;b] = Some v -> rec_num_motives r = 1.
Proof.
  intro k. unfold SingletonStep.project_block.
  destruct (IndexedProject.project [f;c;b]) as [d|] eqn:h.
  - intro. exact (one_motive k h).
  - intro go. exact (one_motive k go).
Qed.

Lemma four f l a b v r :
  decl_kind_of f = DRecursor r ->
  LimitProject.project [f;l;a;b] = Some v -> rec_num_motives r = 1.
Proof.
  intros k. unfold LimitProject.project. rewrite k.
  destruct r as [ns p i m n rules K unsafe].
  destruct m as [|[|m]]; [|reflexivity|]; intro h;
    repeat lazymatch type of h with
    | context [match ?x with _ => _ end] => destruct x; try discriminate
    end.
Qed.

Lemma lead f rest r ts :
  decl_kind_of f = DRecursor r -> scan (f::rest) = Some ts ->
  rec_num_motives r = 1 /\ (rec_num_minors r = 1 \/ rec_num_minors r = 2).
Proof.
  intros k. cbn [scan]. unfold width,read_plain. rewrite k.
  destruct (rec_num_minors r) as [|[|[|n]]];
    try solve [destruct (LimitGate.signature f); discriminate].
  - destruct rest as [|c [|b tail]]; try discriminate.
    destruct (SingletonStep.project_block [f;c;b]) as [v|] eqn:p; [|discriminate].
    intro. split; [exact (three k p)|auto].
  - destruct rest as [|l [|a [|b tail]]]; try discriminate.
    destruct (LimitProject.project [f;l;a;b]) as [v|] eqn:p; [|discriminate].
    intro. split; [exact (four k p)|auto].
Qed.

Theorem cut fuel env ps np specs ds ts :
  derive_inductive fuel env ps np specs = Accept ds ->
  scan (ds ++ env) = Some ts ->
  Forall (fun d => ~transparent d) ds /\
  (length ds = 3 \/ length ds = 4) /\
  exists v tr, scan ds = Some [VDInduct v] /\ scan env = Some tr /\
    ts = VDInduct v :: tr.
Proof.
  intros gen read.
  destruct (Counts.shape gen) as (rs&cs&bs&->&n&pos&meta&opaque).
  destruct rs as [|f rs]; [cbn in n; lia|].
  inversion meta as [|? ? [r [k [m q]]] _]; subst.
  destruct (lead k read) as [one minors].
  split.
  { constructor; [unfold transparent; rewrite k; tauto|].
    destruct rs; [exact opaque|cbn [length] in n; lia]. }
  split; [rewrite !length_app; lia|].
  destruct rs as [|g rs]; [|cbn [length] in n; lia].
  destruct bs as [|b [|z bs]]; try (cbn [length] in m; lia).
  destruct cs as [|c [|d [|a cs]]]; cbn [length] in q; try lia;
    cbn [app scan]; cbn [app scan] in read; unfold width in *; rewrite k,q in *.
  - destruct (SingletonStep.project_block [f;c;b]) as [v|]; [|discriminate].
    destruct (scan env) as [tr|]; [|discriminate].
    injection read as <-. exists v,tr. repeat split; reflexivity.
  - destruct (LimitProject.project [f;c;d;b]) as [v|]; [|discriminate].
    destruct (scan env) as [tr|]; [|discriminate].
    injection read as <-. exists v,tr. repeat split; reflexivity.
Qed.

Print Assumptions one_motive.
Print Assumptions three.
Print Assumptions four.
Print Assumptions lead.
Print Assumptions cut.
