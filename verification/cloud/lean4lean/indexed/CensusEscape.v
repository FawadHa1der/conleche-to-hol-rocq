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
Local Unset Lia Cache.
From Joint Require Import SignalRoute FilterHit.
From Joint Require PeakBatch PeakStep PeakSpectrum FilterBudget.

(** Removing the high probes that use an expensive free outside
    coordinate leaves a pulse and the remaining winners. A cheap
    pulse by itself implies a free marker line. *)
Definition pure h k j u :=
  exists t,In t (FilterBudget.short h k j) /\ val (PeakBatch.ask h k t) u<=ccut h k.

Theorem escape h k u q :
  vlevel_wf (width h k) u -> val [] u=0 -> hit h k u (bcut h k) ->
  (hit h k u (ccut h k) /\ (axes h k u \/ routes h k u) <->
   axes h k u \/ route h k k u \/
   exists j,j<k /\ route h k j u /\
     (bcut h k<val (GuardLimit.point h) u \/ val (line h k j q) u<=ccut h k \/ pure h k j u)).
Proof.
  intros wf zero lo.
  assert (heavy:bcut h k<val (GuardLimit.point h) u -> hit h k u (ccut h k)).
  { intro high. apply (proj2 (proj1 (@top_iff h k u wf)
      (proj2 (@PeakSpectrum.partial h k u wf high)
        (proj2 (@GuardRank.reach h k u wf) (conj zero lo))))). }
  split.
  - intros [hi [ax|[j [le free]]]];[now left|right].
    destruct (Nat.eq_dec j k) as [->|ne];[now left|].
    assert (lt:j<k) by lia.
    destruct (le_dec (val (axis (h+j)) u) (ccut h k)) as [small|big].
    + right. exists j. split;[assumption|]. split;[assumption|].
      right. left. rewrite (proj1 (constant _ _ _ _) free q),side_base by assumption. exact small.
    + destruct (proj1 (@smaller h k j u lt ltac:(lia)) hi) as (r & [<-|mem] & yes & _).
      * left. apply constant. apply (@SignalRoute.local h k k u (S (ccut h k))).
        rewrite last. exact (proj2 (Nat.lt_succ_r _ _) yes).
      * apply in_map_iff in mem as [t [<- mem]].
        right. exists j. split;[assumption|]. split;[assumption|].
        right. right. now exists t.
  - intros [ax|[top|(j & lt & free & answer)]].
    + split;[now apply axis_hit|auto].
    + split;[|right;exists k;auto].
      destruct (le_dec (val (GuardLimit.point h) u) (bcut h k)).
      * apply (@route_hit h k u _ k top). rewrite top_base. lia.
      * apply heavy;lia.
    + split;[|right;exists j;split;[lia|assumption]].
      destruct answer as [large|[cheap|(t & tag & pass)]];[auto| |].
      * apply (@route_hit h k u _ j free). now rewrite <-(proj1 (constant _ _ _ _) free q).
      * exists (PeakBatch.ask h k t). split;[assumption|].
        apply PeakStep.high. now apply filter_In in tag as [tag _].
Qed.

Print Assumptions escape.
