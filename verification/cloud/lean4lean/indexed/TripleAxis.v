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

From Joint Require FilterLight FilterHeavy FilterTotal LastTotal.
From Joint Require SideGame.

From Joint Require Import TripleRow.

From Joint Require Import TripleShape.

From Joint Require Import TriplePack.
From Joint Require FilterReuse.

From Joint Require Import TripleRead.

From Joint Require Import TripleAsk.
Local Abbreviation oracle := FilterReuse.oracle.

From Joint Require Import TripleFill.

Definition low h k f :=
  asks h k (h+k) f (indices k) (MarkerCount.tickets h k).

Definition zeros h k (f:book) (g:oracle) :=
  existsb (fun j=>fst (f j)=?0) (indices k) ||
  existsb (fun x=>(g x=?0) && (0 <? val x (peak (h+k)))) (low h k f).

Lemma zero_ok h k u f g : 0<h -> bcut h k<val (point h) u ->
  read h k (h+k) u f k -> true_on u (low h k f) g ->
  (zeros h k f g=true <-> axes h k u).
Proof.
  intros pos heavy logged same.
  assert (off:forall j,j<k -> (fst (f j)=0 <-> val (axis (h+j)) u=0)).
  { intros j lt. rewrite (proj1 (logged j lt)). unfold anchor. rewrite plain by assumption.
    symmetry;apply axis_test;lia. }
  unfold zeros. rewrite orb_true_iff,!existsb_exists. split.
  - intros [[j [mem fired]]|[x [mem fired]]].
    + apply in_seq in mem. apply Nat.eqb_eq in fired. exists (h+j). split;[lia|now apply (off j ltac:(lia))].
    + rewrite same,andb_true_iff,Nat.eqb_eq,Nat.ltb_lt in fired by assumption.
      destruct fired as [cheap live]. destruct (@GuardFocus.attain (h+k) x 1 ltac:(lia) live) as [i [p on]].
      exists i. split;[pose proof (WinnerFocus.size p);now rewrite code_length in H|].
      pose proof (@GuardLimit.monotone u _ _ (@axis_le _ _ on)). lia.
  - intro free. apply (proj2 (@FilterReuse.precost h k u (fun x=>val x u) pos
      ltac:(intros x _;reflexivity))) in free.
    unfold FilterReuse.free in free. rewrite existsb_exists in free.
    destruct free as [x [[<-|mem] fired]].
    + rewrite andb_true_iff,Nat.eqb_eq in fired. lia.
    + apply in_map_iff in mem as [t [<- listed]].
      destruct (in_dec PeakSplit.eqtag t (blocks h k (indices k))) as [hit|miss].
      * apply in_flat_map in hit as [j [m use]]. left;exists j;split;[assumption|].
        apply in_seq in m. assert (lt:j<k) by lia.
        rewrite Nat.eqb_eq,off by assumption. rewrite andb_true_iff,Nat.eqb_eq in fired.
        assert (le:val (axis (h+j)) u<=val (GuardCover.readout h k t) u).
        { apply GuardLimit.monotone,axis_le. exact (@enabled h k j (h+k) lt t use ltac:(lia)). }
        lia.
      * right. assert (m:In (GuardCover.readout h k t) (low h k f)).
        { apply in_or_app;left. change (In (row (h+k) t)
            (map (row (h+k)) (rest h k (indices k) (MarkerCount.tickets h k)))).
          apply in_map,inside;tauto. }
        exists (GuardCover.readout h k t). split;[assumption|now rewrite same by assumption].
Qed.

Lemma paths h k d u f : 0<d -> read h k d u f k ->
  (existsb (routeb d f) (indices k)=true <-> free_line h k k u).
Proof.
  intros pos logged. rewrite existsb_exists. split.
  - intros [j [m fired]]. apply in_seq in m. exists j;split;[lia|].
    now apply (proj1 (@joint h k d u f j pos ltac:(lia) logged)).
  - intros [j [lt free]]. exists j;split;[apply in_seq;lia|].
    now apply (proj1 (@joint h k d u f j pos lt logged)).
Qed.

Print Assumptions zero_ok.
Print Assumptions paths.
