(** On the heavy branch the ordinary low batch is also a support
    test and supplies a bound for every route base. *)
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
From Joint Require GuardDrop GuardBound GuardCover GuardLimit GuardBudget GuardRaise
  GuardSignal GuardRank GuardRay GuardOrigin GuardRaised GuardBlock GuardFocus GuardMachine.
Local Abbreviation bcut h k := (S (width h k)).
Local Abbreviation ccut h k := (S (S (width h k))).
From Joint Require Import PeakCuts.

From Joint Require PeakCount PeakSpectrum.

From Joint Require PeakBatch.

From Joint Require Import PeakEdit.

From Joint Require PeakPack PeakRepair.

From Joint Require PeakLower SignalRouteFast.

From Joint Require PeakMachine PeakInterpolate PeakSpecial.

From Joint Require PeakStep PeakDecision.
From Joint Require PeakSplit PeakExact.
From Joint Require Import SignalRoute.

From Joint Require FilterCount.

From Joint Require FilterBudget.
Import SignalRouteFast.
Local Abbreviation point := GuardLimit.point.
Local Abbreviation total := PeakMachine.total.

From Joint Require Import FilterHit.


Definition oracle := list nat -> nat.
Local Abbreviation low := GuardCover.batch.
Local Abbreviation tail h k := (map (GuardCover.readout h k) (MarkerCount.tickets h k)).
Definition agrees h k u (f:oracle) := forall x,In x (low h k) -> f x=val x u.
Definition free h k (f:oracle) :=
  existsb (fun x=> (f x=?0) && (0 <? val x (peak (h+k)))) (low h k).
Definition passes h k (f:oracle) :=
  existsb (fun x=> (f x<=?bcut h k) && (bcut h k <? val x (out h k))) (low h k).
Definition high h k (f:oracle) := fold_right Nat.max 0 (map f (low h k)).

Lemma singleton h k i : 0<h -> i<h+k ->
  exists x,In x (low h k) /\ 0<nth i x 0 /\ forall j,nth j x 0<=nth j (spike i (ccut h k)) 0.
Proof.
  intros pos lt.
  destruct (@GuardCover.cover h k (spike i (ccut h k)) (@pays_axis h k i _ lt))
    as (x & m & hi & le).
  exists x. split;[assumption|]. split;[|assumption].
  destruct (Nat.eq_dec (nth i x 0) 0) as [off|];[|lia].
  assert (eq:val x (out h k)=val [] (out h k)).
  { apply SignalRoute.ext. intro j. specialize (le j). rewrite slot in le.
    rewrite nth_overflow with (l:=@nil nat) by (cbn;lia).
    destruct (Nat.eqb_spec j i);subst;lia. }
  exfalso. apply (@MarkerWorld.misses h k []). split.
  - rewrite MarkerWorld.low by assumption. lia.
  - now rewrite <-eq.
Qed.

Lemma precost h k u f : 0<h -> agrees h k u f ->
  (free h k f=true <-> axes h k u).
Proof.
  intros pos same. unfold free. rewrite existsb_exists. split.
  - intros (x & m & test). rewrite same,andb_true_iff,Nat.eqb_eq,Nat.ltb_lt in test by assumption.
    destruct test as [off live].
    destruct (@GuardFocus.attain (h+k) x 1 ltac:(lia) live) as [i [p on]].
    exists i. split;[pose proof (WinnerFocus.size p);now rewrite code_length in H|].
    pose proof (@GuardLimit.monotone u _ _ (@axis_le _ _ on)). lia.
  - intros (i & lt & off). destruct (@singleton h k i pos lt) as (x & m & on & le).
    exists x. split;[assumption|]. rewrite same,andb_true_iff,Nat.eqb_eq,Nat.ltb_lt by assumption.
    pose proof (@GuardLimit.monotone u _ _ le).
    pose proof (proj1 (@axis_test u i (ccut h k) ltac:(lia)) off).
    pose proof (@peak_lower (h+k) x i lt). lia.
Qed.

Lemma low_test h k u f : agrees h k u f -> (passes h k f=true <-> hit h k u (bcut h k)).
Proof.
  intro same. unfold passes,hit. rewrite existsb_exists,GuardCover.sufficient.
  split;intros [x [m test]];exists x;split;try assumption.
  - rewrite same,andb_true_iff,Nat.leb_le,Nat.ltb_lt in test by assumption. exact test.
  - rewrite same,andb_true_iff,Nat.leb_le,Nat.ltb_lt by assumption. exact test.
Qed.

Lemma cap h k u f : 0<h -> agrees h k u f ->
  forall j,j<=k -> val (line h k j 0) u<=high h k f.
Proof.
  intros pos same j lt.
  assert (upper:forall x,In x (low h k) -> val x u<=high h k f).
  { intros x m. rewrite <-(same x m). unfold high. pose proof (in_map f _ _ m) as member.
    clear -member. revert member. generalize (map f (low h k)). intros xs.
    induction xs as [|a xs ih];[intros []|]. cbn. intros [->|mem];[lia|specialize (ih mem);lia]. }
  destruct (Nat.eq_dec j k) as [->|ne].
  - rewrite top_base. apply upper. now left.
  - rewrite side_base by lia. destruct (@singleton h k (h+j) pos ltac:(lia)) as [x [m [on _]]].
    exact (Nat.le_trans _ _ _ (@GuardLimit.monotone u _ _ (@axis_le _ _ on)) (upper x m)).
Qed.

Print Assumptions singleton.
Print Assumptions precost.
Print Assumptions low_test.
Print Assumptions cap.
