(** Independent passes compute constructors, branches, motives and
    recursors. Only successful runs are counted. No assumptions about
    the caller's claimed metadata or the environment are needed. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax InductiveUtils Inductive.
From Joint Require Import Generated PrefixMatchDelta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition count (ts:list ind_checked) :=
  length (flat_map (fun t => spec_ctors (checked_spec t)) ts).

Lemma constructors cs n i f env ps stats s ds z :
  check_ctors cs n i f env ps stats s = Accept (ds,z) ->
  length ds = length cs /\ Forall (fun d => ~transparent d) ds.
Proof.
  induction cs as [|c cs ih] in i,s,ds,z|-*; cbn [check_ctors]; intro h.
  - injection h as <- <-. split; constructor.
  - do 3 (apply accepted_bind in h as (?&_&h)).
    apply accepted_bind in h as ([[fields body] st]&_&h).
    do 3 (apply accepted_bind in h as (?&_&h)).
    apply accepted_bind in h as ([tail w]&go&h).
    injection h as <- <-. destruct (ih _ _ _ _ go) as [len ok].
    split; [cbn; now rewrite len|constructor; [exact (fun h=>h)|exact ok]].
Qed.

Lemma all_constructors ts f env ps stats s ds z :
  check_all_ctors ts f env ps stats s = Accept (ds,z) ->
  length ds = count ts /\ Forall (fun d => ~transparent d) ds.
Proof.
  induction ts as [|t ts ih] in s,ds,z|-*; cbn [check_all_ctors]; intro h.
  - injection h as <- <-. split; constructor.
  - apply accepted_bind in h as ([first st]&go&h).
    apply accepted_bind in h as ([tail w]&rest&h).
    injection h as <- <-. destruct (constructors go) as [a ok].
    destruct (ih _ _ _ rest) as [b more].
    split; [unfold count in *; cbn; now rewrite !length_app,a,b|now apply Forall_app].
Qed.

Lemma branches cs i f env ps stats ms s ds z :
  build_minors cs i f env ps stats ms s = Accept (ds,z) ->
  length ds = length cs.
Proof.
  induction cs as [|c cs ih] in s,ds,z|-*; cbn [build_minors]; intro h.
  - injection h as <- <-. reflexivity.
  - apply accepted_bind in h as (ty&_&h).
    apply accepted_bind in h as ([[fields body] st]&_&h).
    apply accepted_bind in h as ([args st1]&_&h).
    apply accepted_bind in h as ([ihs st2]&_&h).
    destruct (nth_error ms i) as [m|]; [|discriminate].
    apply accepted_bind in h as ([tail w]&rest&h). injection h as <- <-.
    cbn. now rewrite (ih _ _ _ rest).
Qed.

Lemma all_branches ts i f env ps stats ms s ds z :
  build_all_minors ts i f env ps stats ms s = Accept (ds,z) ->
  length ds = count ts.
Proof.
  induction ts as [|t ts ih] in i,s,ds,z|-*; cbn [build_all_minors]; intro h.
  - injection h as <- <-. reflexivity.
  - apply accepted_bind in h as ([first st]&go&h).
    apply accepted_bind in h as ([tail w]&rest&h).
    injection h as <- <-. rewrite length_app,(branches go),(ih _ _ _ _ rest).
    unfold count. cbn. now rewrite length_app.
Qed.

Lemma motives ts stats elim s :
  length (fst (build_motives ts stats elim s)) = length ts.
Proof.
  induction ts as [|t ts ih] in s|-*; [reflexivity|].
  cbn [build_motives].
  repeat match goal with |- context [ind_fresh ?x ?y ?z ?w] => destruct (ind_fresh x y z w) end.
  match goal with |- context [build_motives ts stats elim ?arg] =>
    specialize (ih arg); destruct (build_motives ts stats elim arg) as [ms z] end.
  cbn in *. now f_equal.
Qed.

Definition metadata m n d := exists r,
  decl_kind_of d = DRecursor r /\ rec_num_motives r = m /\ rec_num_minors r = n.

Lemma recursors xs i stats ps ms bs k ds :
  build_recursors xs i stats ps ms bs k = Accept ds ->
  length ds = length xs /\ Forall (metadata (length ms) (length bs)) ds.
Proof.
  induction xs as [|x xs ih] in i,ds|-*; cbn [build_recursors]; intro h.
  - injection h as <-. split; constructor.
  - apply accepted_bind in h as (d&one&h).
    apply accepted_bind in h as (tail&rest&h). injection h as <-.
    destruct (ih _ _ rest) as [len ok].
    split; [cbn; now rewrite len|constructor; [|exact ok]].
    unfold build_recursor in one. apply accepted_bind in one as (rs&_&one).
    injection one as <-. eexists. repeat split; reflexivity.
Qed.

Print Assumptions constructors.
Print Assumptions all_constructors.
Print Assumptions branches.
Print Assumptions all_branches.
Print Assumptions motives.
Print Assumptions recursors.

(** Even a mutual block emits one recursor per family. The motive count
    is that same number. Each recursor records the total constructor count. *)
Theorem shape f env ps np specs ds :
  derive_inductive f env ps np specs = Accept ds ->
  exists recs ctors inds,
    ds = recs ++ ctors ++ inds /\
    length recs = length inds /\ 0 < length inds /\
    Forall (metadata (length inds) (length ctors)) recs /\
    Forall (fun d => ~transparent d) (ctors ++ inds).
Proof.
  destruct specs as [|first rest]; [discriminate|].
  unfold derive_inductive. intro h.
  do 4 (apply accepted_bind in h as (x&_&h); clear x).
  apply accepted_bind in h as ([[params ty] s]&_&h).
  apply accepted_bind in h as ([[|head tail] state]&_&h); [discriminate|].
  cbn zeta in h.
  apply accepted_bind in h as ([ctors s1]&co&h).
  apply accepted_bind in h as (large&_&h).
  apply accepted_bind in h as (k&_&h).
  apply accepted_bind in h as (fresh&_&h).
  destruct (build_motives _ _ _ _) as [ms s2] eqn:built in h.
  apply accepted_bind in h as ([minors s3]&br&h).
  apply accepted_bind in h as (recs&made&h).
  injection h as <-.
  destruct (recursors made) as [n all].
  destruct (all_constructors co) as [c safe].
  pose proof (all_branches br) as b.
  match type of built with build_motives ?ts ?stats ?elim ?s = _ =>
    pose proof (motives ts stats elim s) as m end.
  rewrite built in m. cbn [fst] in m.
  exists recs,ctors. match goal with |- exists _, recs ++ ctors ++ ?ds = _ /\ _ => exists ds end.
  split; [reflexivity|]. cbn [length]. rewrite length_map.
  split; [now rewrite n,m|]. split; [apply Nat.lt_0_succ|].
  split; [now rewrite m,b,<-c in all|].
  apply Forall_app. split; [exact safe|].
  constructor; [exact (fun x=>x)|].
  apply Forall_forall. intros d inside. apply in_map_iff in inside as (t&<-&_).
  exact (fun x=>x).
Qed.

Print Assumptions shape.
