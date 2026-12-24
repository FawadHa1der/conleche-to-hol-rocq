(** These points suffice to find the critical crossing for *any*
    hidden input, including inputs above the reference. *)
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
From Joint Require Import MarkerCount MarkerWorld.
From Joint Require MarkerRepair MarkerSplit.
From Joint Require Import MarkerModel.
Local Abbreviation amount := MarkerSplit.charge.
Local Abbreviation goal := WindowExactLower.goal.

From Joint Require MarkerLower.
From Joint Require GuardLimit GuardDrop GuardFocus GuardBound GuardMachine.

Definition readout h k (t:tag) :=
  GuardFocus.probe (S (width h k)) (fst (snd t)) (snd (snd t)).

Definition batch h k := GuardLimit.point h :: map (readout h k) (tickets h k).

Theorem size h k : length (batch h k)=S (amount h k).
Proof. unfold batch. cbn [length]. now rewrite length_map,MarkerCount.count. Qed.

Lemma exposed h k xs : code h xs<>repeat true h ->
  S (width h k)<val xs (out h k) ->
  S (width h k)<val xs (if val xs (outside h k)=?0
    then reference h else reference (width h k)).
Proof.
  intros partial high. unfold out,WindowWorld.out,WindowWorld.base,wrap,floor in high.
  cbn [vlevel_eval] in high. rewrite strat_numeral_eval in high.
  pose proof (proj2 (SupportWeight.signal h xs (strat_numeral (S (S (width h k))))) partial).
  pose proof (proj2 (SupportWeight.signal h xs (VLParam (h+k))) partial).
  pose proof (GuardDrop.covers h xs).
  destruct (Nat.eqb_spec (val xs (outside h k)) 0) as [zero|live].
  - rewrite zero in high. cbn [vlevel_imax_nat] in high. lia.
  - pose proof (@MarkerRepair.cheaper h k xs live).
    pose proof (@outside_le h k (width h k) xs ltac:(unfold width;lia)).
    pose proof (GuardDrop.covers (width h k) xs).
    unfold vlevel_imax_nat in high. destruct (val xs (outside h k));lia.
Qed.

Lemma partial_width h k xs : code h xs<>repeat true h ->
  code (width h k) xs<>repeat true (width h k).
Proof.
  intros ne all. apply ne,GuardLimit.full.
  intros i lt. apply (proj1 (GuardLimit.full _ _) all). unfold width. lia.
Qed.

Theorem cover h k xs : S (width h k)<val xs (out h k) ->
  exists ys, In ys (batch h k) /\ S (width h k)<val ys (out h k) /\
    forall i, nth i ys 0<=nth i xs 0.
Proof.
  intro high. destruct (list_eq_dec Bool.bool_dec (code h xs) (repeat true h)) as [all|ne].
  { exists (GuardLimit.point h). split;[now left|].
    split;[apply GuardLimit.high|now apply GuardLimit.least]. }
  pose proof (@exposed h k xs ne high) as big.
  destruct (Nat.eqb_spec (val xs (outside h k)) 0) as [off|live].
  - destruct (@GuardFocus.reduce h (S (width h k)) xs ltac:(unfold width;lia) ne big)
      as [i [pos [mask [top le]]]].
    exists (GuardFocus.probe (S (width h k)) (code h xs) i).
    split.
    + right. apply in_map_iff. exists (false,(code h xs,i)). split;[reflexivity|].
      apply MarkerCount.listed,WinnerLower.label. rewrite code_length. auto.
    + split;[unfold out;cbn [vlevel_eval];lia|assumption].
  - destruct (@GuardFocus.reduce (width h k) (S (width h k)) xs ltac:(lia)
      (@partial_width h k xs ne) big) as [i [pos [mask [top le]]]].
    set (ys:=GuardFocus.probe (S (width h k)) (code (width h k) xs) i).
    fold ys in mask,top,le. exists ys.
    destruct (masks h k xs) as [cut keep]. fold (width h k) in cut,keep.
    assert (actual : firstn k (List.tl (code (width h k) xs))<>repeat false k) by tauto.
    split.
    + right. apply in_map_iff. exists (true,(code (width h k) xs,i)). split;[reflexivity|].
      apply MarkerCount.listed,WindowExactCount.listed. unfold window. rewrite code_length,cut. auto.
    + split;[|exact le]. destruct (masks h k ys) as [_ again].
      fold (width h k) in again. rewrite mask in again.
      assert (on : val ys (outside h k)<>0) by tauto.
      unfold out,WindowWorld.out,WindowWorld.base,wrap. cbn [vlevel_eval].
      unfold vlevel_imax_nat. destruct (val ys (outside h k));lia.
Qed.

Theorem sufficient h k u :
  (exists xs, leap u (out h k) (S (width h k)) xs) <->
  exists ys, In ys (batch h k) /\ leap u (out h k) (S (width h k)) ys.
Proof.
  split;[|intros (ys & _ & ok);now exists ys].
  intros [xs [lo hi]]. destruct (@cover h k xs hi) as (ys & mem & top & le).
  exists ys. split;[assumption|]. split;[|assumption].
  exact (Nat.le_trans _ _ _ (@GuardLimit.monotone u ys xs le) lo).
Qed.

Definition finds h k n (a:machine n) :=
  forall u, vlevel_wf (width h k) u ->
    (run a u=true <-> exists xs, leap u (out h k) (S (width h k)) xs).

Theorem exact_cut h k n : 0<h ->
  ((exists a:machine n, finds h k a) <-> S (amount h k)<=n).
Proof.
  intro pos. split.
  - intros [a finds_all]. apply (@GuardBound.necessary h k collapsed n a pos (or_introl eq_refl)).
    intros u bound. rewrite (finds_all u (proj1 bound)).
    symmetry. exact (@GuardBound.criterion h k u collapsed pos (or_introl eq_refl) bound).
  - intro le. rewrite <-size in le.
    destruct (@GuardMachine.room h k _ n le) as [a ok].
    exists a. intros u _. rewrite ok. symmetry. apply sufficient.
Qed.

Theorem optimum h k P n : 0<h -> goal h k P ->
  ((exists a:machine n, GuardBound.solves h k P a) <-> S (amount h k)<=n).
Proof.
  intros pos choice. split.
  - intros [a ok]. exact (@GuardBound.necessary h k P n a pos choice ok).
  - intros enough. destruct (proj2 (@exact_cut h k n pos) enough) as [a works].
    exists a. intros u bound. rewrite (works u (proj1 bound)).
    symmetry. exact (@GuardBound.criterion h k u P pos choice bound).
Qed.

Print Assumptions size.
Print Assumptions exposed.
Print Assumptions cover.
Print Assumptions sufficient.
Print Assumptions exact_cut.
Print Assumptions optimum.
