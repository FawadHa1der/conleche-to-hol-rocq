(** Chase origin intervals, ignoring all positive valuations. Each
    successful step consumes a row permanently. No rank scan is needed. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace ZeroFaceBlock.
From Joint Require Import ZeroFaceLive.
From Joint Require Import ZeroFaceTotal.
From Joint Require Import ZeroFaceExamples.
From Joint Require Import AxisPrefix.
From Joint Require Import AxisPrefixRow.

Definition stepb (J:ranks) b (p:entry) :=
  (val [] (J (fst p)) <=? b) && (b <? val [] (snd p)).

Fixpoint walk (J:ranks) (rs:list entry) fuel b :=
  match fuel with
  | 0 => b
  | S k => match find (stepb J b) rs with
           | None => b
           | Some (_,v) => walk J rs k (val [] v)
           end
  end.
Definition frontier J rs := walk J rs (length rs) 0.

Definition pending (rs:list entry) b :=
  length (filter (fun p => b <? val [] (snd p)) rs).

Lemma fewer rs b d : b <= d -> pending rs d <= pending rs b.
Proof.
  intro le. unfold pending. induction rs as [|[n v] rs ih];[reflexivity|].
  cbn [filter snd]. destruct (Nat.ltb_spec b (val [] v)),(Nat.ltb_spec d (val [] v));
    cbn [length];lia.
Qed.

Lemma consumes rs n v b : In (n,v) rs -> b < val [] v -> pending rs (val [] v) < pending rs b.
Proof.
  induction rs as [|[j w] rs ih];[contradiction|]. intros [e|m] lt.
  - injection e as -> ->. pose proof (fewer rs (Nat.lt_le_incl _ _ lt)).
    unfold pending in *. cbn [filter snd]. rewrite Nat.ltb_irrefl,(proj2 (Nat.ltb_lt _ _) lt).
    cbn [length]. lia.
  - specialize (ih m lt). unfold pending in *. cbn [filter snd].
    destruct (Nat.ltb_spec b (val [] w)),(Nat.ltb_spec (val [] v) (val [] w));cbn [length];lia.
Qed.

Lemma walk_spec J rs fuel b : pending rs b <= fuel ->
  (forall i, b <= i -> i < walk J rs fuel b ->
    exists n v, In (n,v) rs /\ leap (J n) v i []) /\
  (forall n v, In (n,v) rs -> ~leap (J n) v (walk J rs fuel b) []).
Proof.
  revert b. induction fuel as [|fuel ih];intros b bound;cbn [walk].
  - split;[intros;lia|]. intros n v m [lo hi]. pose proof (consumes m hi). lia.
  - destruct (find (stepb J b) rs) as [[n v]|] eqn:look.
    + apply find_some in look as [m y]. unfold stepb in y. cbn [fst snd] in y.
      rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt in y. destruct y as [a c].
      pose proof (consumes m c) as drop. destruct (ih (val [] v) ltac:(lia)) as [prev last].
      split;[|exact last]. intros i start stop.
      destruct (Nat.lt_ge_cases i (val [] v));[|now apply prev].
      exists n,v. split;[assumption|]. unfold leap. lia.
    + split;[intros;lia|]. intros n v m [lo hi].
      pose proof (find_none _ _ look _ m) as y. unfold stepb in y. cbn [fst snd] in y.
      rewrite (proj2 (Nat.leb_le _ _) lo),(proj2 (Nat.ltb_lt _ _) hi) in y. discriminate.
Qed.

Theorem frontier_spec J rs :
  (forall i, i < frontier J rs -> crosses J rs i) /\
  (forall n v, In (n,v) rs -> ~leap (J n) v (frontier J rs) []).
Proof.
  assert (cap : pending rs 0 <= length rs) by (unfold pending;apply filter_length_le).
  destruct (@walk_spec J rs (length rs) 0 cap) as [a c]. split;[|exact c].
  intros i lt. destruct (a i (Nat.le_0_l _) lt) as (n & v & m & l). now exists n,v,[].
Qed.

Print Assumptions fewer.
Print Assumptions consumes.
Print Assumptions walk_spec.
Print Assumptions frontier_spec.
