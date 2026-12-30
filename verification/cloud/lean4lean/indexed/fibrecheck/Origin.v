(** Distinguish a certificate from an operational history. Allow arbitrary
    inputs, fuels, mutual blocks and interleavings of these two APIs.
    Every successful inductive derivation puts at least one actual family
    in its result. Ordinary batches only prepend plain rows. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Declarations Inductive.
From Joint Require Import Generated PrefixMatchRead LimitGate.
From Grove Require SelectorPublic.
From FibreCheck Require Import Exposure.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition is_family d :=
  match decl_kind_of d with DInductive _ => True | _ => False end.

Lemma generated_family f prior ps np specs ds :
  derive_inductive f prior ps np specs = Accept ds -> Exists is_family ds.
Proof.
  destruct specs as [|first rest]; [discriminate|].
  unfold derive_inductive. intro h.
  do 4 (apply accepted_bind in h as (x&_&h); clear x).
  apply accepted_bind in h as ([[params ty] s]&_&h).
  apply accepted_bind in h as ([[|head tail] state]&_&h); [discriminate|].
  cbn zeta in h.
  apply accepted_bind in h as ([ctors s1]&_&h).
  apply accepted_bind in h as (large&_&h).
  apply accepted_bind in h as (k&_&h).
  apply accepted_bind in h as (fresh&_&h).
  destruct (build_motives _ _ _ _) as [motives s2] eqn:built in h.
  apply accepted_bind in h as ([minors s3]&_&h).
  apply accepted_bind in h as (recs&_&h).
  injection h as <-. apply Exists_app. right. apply Exists_app. right.
  left. exact I.
Qed.

Lemma admission_family f prior types ctors recs out :
  admit_inductive f prior types ctors recs = Accept out -> Exists is_family out.
Proof.
  intros h. destruct (generated_only h) as (d&ds&i&specs&generated&_&_&_&go&_&->).
  apply Exists_app. left. exact (generated_family go).
Qed.

Inductive reachable : environment -> Prop :=
| initial : reachable []
| ordinary f prior rs out : reachable prior ->
    check_declarations f prior rs = Accept out -> reachable out
| inductive f prior types ctors recs out : reachable prior ->
    admit_inductive f prior types ctors recs = Accept out -> reachable out.

Theorem invariant ds : reachable ds ->
  Forall (fun d => width d = plain) ds \/ Exists is_family ds.
Proof.
  induction 1 as [|f prior rs out _ ih go|f prior ts cs rs out _ _ go].
  - left. constructor.
  - destruct (SelectorPublic.rows go) as (ds&->&_&ws).
    destruct ih as [all|some].
    + left. now apply Forall_app.
    + right. now apply Exists_app; right.
  - right. exact (admission_family go).
Qed.

Theorem generated_reachable : reachable block.
Proof. exact (@inductive 2 [] [indB] [ctorL;ctorR] [small] block initial eq_refl). Qed.

Theorem required kind body : reachable (table kind body) ->
  exists info, kind = DInductive info.
Proof.
  intro h. destruct (invariant h) as [all|some].
  - inversion all as [|d ds bad _]; subst. discriminate bad.
  - apply Exists_exists in some as [d [[<-|[<-|[<-|[<-|[]]]]] ok]];
      try contradiction.
    destruct kind; try contradiction. eauto.
Qed.

Theorem excluded : ~reachable changed.
Proof. intro h. destruct (required h) as [info eq]. discriminate eq. Qed.

Print Assumptions generated_family.
Print Assumptions admission_family.
Print Assumptions invariant.
Print Assumptions generated_reachable.
Print Assumptions required.
Print Assumptions excluded.
