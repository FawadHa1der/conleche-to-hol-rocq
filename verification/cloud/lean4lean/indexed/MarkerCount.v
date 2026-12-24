(** Outer and marker-only edits coexist. Keep both kinds of label
    even when the numerical winner index is the same. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseGate SparseQueries HiddenModel HiddenCount.
From Joint Require Import SupportWeight.

From Joint Require SupportLadder.
From Joint Require Import WinnerPeak.
From Joint Require Import WinnerErase.
From Joint Require Import WinnerFocus.
From Joint Require Import WinnerWorld.
From Joint Require Import WinnerCount.
From Joint Require Import WinnerLower.
From Joint Require Import WindowCount WindowGuard.
From Joint Require Import WindowWorld BlindRowMachine BothTotal.
From Joint Require WinnerGame.

From Joint Require Import WindowLower WindowExact WindowExactCount.

From Joint Require WindowExactLower.

Lemma inside_count h : length (active h) = h*2^(h-1)-h.
Proof.
  pose proof (enough h) as le.
  assert (nd : NoDup (pairs (repeat true h) ++ active h)).
  { apply NoDup_app;[apply WinnerCount.unique|apply NoDup_filter,WinnerCount.distinct|].
    intros [w i] x y. apply member in x as [-> _]. apply label in y. tauto. }
  assert (sub : incl (pairs (repeat true h) ++ active h) (pool h)).
  { intros [w i] mem. apply in_app_iff in mem. unfold pool. rewrite found,lengths.
    destruct mem as [m|m];[apply member in m as [-> hit];rewrite repeat_length|apply label in m];tauto. }
  pose proof (NoDup_incl_length nd sub) as hi.
  rewrite WinnerCount.count,length_app in hi. unfold pairs in hi.
  rewrite length_map,number,SupportLadder.full in hi. lia.
Qed.

Definition tag := (bool * (word*nat))%type.
Definition tickets h k : list tag :=
  map (fun z=>(true,z)) (labels h k) ++ map (fun z=>(false,z)) (active h).

Lemma listed h k b z : In (b,z) (tickets h k) <->
  if b then In z (labels h k) else In z (active h).
Proof.
  unfold tickets. rewrite in_app_iff,!in_map_iff.
  destruct b;split;try (intros [[x [eq hit]]|[x [eq hit]]];congruence).
  - intro m. left. exists z. auto.
  - intro m. right. exists z. auto.
Qed.

Lemma distinct h k : NoDup (tickets h k).
Proof.
  assert (lift : forall (b:bool) (xs:list (word*nat)), NoDup xs -> NoDup (map (fun z=>(b,z)) xs)).
  { intros b xs nd. induction nd;cbn;constructor;auto.
    intro bad. apply in_map_iff in bad as [z [eq hit]]. congruence. }
  unfold tickets. apply NoDup_app.
  - apply lift,unique_labels.
  - apply lift,NoDup_filter,WinnerCount.distinct.
  - intros t a b. apply in_map_iff in a as [x [<- _]],b as [y [bad _]]. discriminate.
Qed.

Lemma count h k :
  length (tickets h k) = WindowExactCount.charge h k + (h*2^(h-1)-h).
Proof.
  unfold tickets. now rewrite length_app,!length_map,WindowExactCount.count,inside_count.
Qed.

Print Assumptions inside_count.
Print Assumptions listed.
Print Assumptions distinct.
Print Assumptions count.
