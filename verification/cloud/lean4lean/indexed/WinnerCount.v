(** Counting mutually exclusive edits on a single adaptive path. *)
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

Definition pairs w := map (fun i => (w,i)) (positions w).
Definition pool d := flat_map pairs (words d).

Lemma member w r i : In (r,i) (pairs w) <-> r = w /\ In i (positions w).
Proof.
  unfold pairs. rewrite in_map_iff. split.
  - intros [j [h m]]. now injection h as <- <-.
  - intros [-> m]. now exists i.
Qed.

Lemma unique w : NoDup (pairs w).
Proof.
  unfold pairs. generalize (fresh w). generalize (positions w). intros ids nd.
  induction nd as [|i l free nd ih];[constructor|]. cbn [map]. constructor;[|exact ih].
  intro hit. apply in_map_iff in hit as [j [h m]]. injection h as ->. contradiction.
Qed.

Lemma found ws w i :
  In (w,i) (flat_map pairs ws) <-> In w ws /\ In i (positions w).
Proof.
  rewrite in_flat_map. split.
  - intros [r [m h]]. apply member in h as [-> ok]. auto.
  - intros [m h]. exists w. rewrite member. auto.
Qed.

Lemma distinct d : NoDup (pool d).
Proof.
  unfold pool. generalize (SparseQueries.distinct d). generalize (words d). intros ws nd.
  induction nd as [|w l free nd ih];[constructor|].
  cbn [flat_map]. apply NoDup_app;[apply unique|assumption|].
  intros [r i] a b. apply member in a as [-> _]. apply found in b. tauto.
Qed.

Lemma extend ws b :
  length (flat_map pairs (map (cons b) ws)) =
  length (flat_map pairs ws) + if b then length ws else 0.
Proof.
  induction ws as [|w ws ih];[destruct b;reflexivity|].
  cbn [map flat_map]. rewrite !length_app,ih. unfold pairs. rewrite !length_map,!number.
  destruct b;cbn [weight length];lia.
Qed.

Lemma count d : length (pool d) = d * 2^(d-1).
Proof.
  unfold pool. induction d as [|d ih];[reflexivity|].
  cbn [words]. rewrite flat_map_app,length_app,!extend,SparseQueries.count,ih.
  destruct d;[reflexivity|]. cbn [Nat.sub Nat.pow]. rewrite !Nat.sub_0_r. cbn [Nat.pow]. nia.
Qed.

Lemma pack {A B:Type} (rel:A -> B -> Prop) tags : NoDup tags ->
  (forall a a' x, In a tags -> In a' tags -> rel a x -> rel a' x -> a = a') ->
  forall observations, (forall a, In a tags -> exists x, In x observations /\ rel a x) ->
  length tags <= length observations.
Proof.
  induction 1 as [|a tags free nd ih];intros separate xs cover;[cbn;lia|].
  destruct (cover a (or_introl eq_refl)) as [x [m hit]].
  destruct (in_split _ _ m) as [l [r ->]].
  assert (sub : forall b, In b tags -> exists y, In y (l++r) /\ rel b y).
  { intros b mb. destruct (cover b (or_intror mb)) as [y [has ok]].
    exists y. split;[|exact ok]. apply in_app_iff.
    apply in_app_iff in has as [left|[<-|right]];auto.
    exfalso. apply free.
    rewrite (separate a b x (or_introl eq_refl) (or_intror mb) hit ok). exact mb. }
  specialize (ih (fun b c z m n => separate b c z (or_intror m) (or_intror n)) _ sub).
  rewrite length_app in *. cbn [length]. lia.
Qed.

Print Assumptions member.
Print Assumptions unique.
Print Assumptions found.
Print Assumptions distinct.
Print Assumptions extend.
Print Assumptions count.
Print Assumptions pack.
