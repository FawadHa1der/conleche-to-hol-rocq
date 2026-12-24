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

From Joint Require Import TripleAxis.

Definition decide h k m z t f g :=
  (z=?0) && (paid (h+k) f (indices k) || hitb (h+k) (low h k f) g) &&
    (zeros h k f g || existsb (routeb (h+k) f) (indices k) || (t<=?m)).

Lemma heavy_test h k u f g :
  0<h -> vlevel_wf (width h k) u -> bcut h k<val (point h) u ->
  read h k (h+k) u f k -> true_on u (low h k f) g ->
  let m:=val (point h) u in
  (decide h k m (val [] u) (val (line h k k (S m)) u) f g=true <-> total h k u).
Proof.
  intros pos wf high logged same m.
  assert (rt:routes h k u <-> free_line h k k u \/ val (line h k k (S m)) u<=m).
  { assert (e:route h k k u <-> val (line h k k (S m)) u<=m).
    { unfold route. cbv zeta. rewrite top_base. reflexivity. }
    rewrite <-e. split.
    - intros [j [le free]]. destruct (Nat.eq_dec j k) as [->|ne];[auto|left;exists j;split;auto;lia].
    - intros [[j [lt free]]|free];[exists j|exists k];split;auto;lia. }
  assert (test:hit h k u (bcut h k) <->
    paid (h+k) f (indices k)=true \/ found (h+k) (low h k f) u).
  { unfold low. rewrite <-(@exchange h k (h+k) u f _ _ ltac:(lia) (@all_fit h k pos) logged).
    rewrite PeakExact.early. change (PeakExact.first h k u \/ val (point h) u<=bcut h k <-> PeakExact.first h k u).
    intuition lia. }
  unfold decide,total. rewrite !andb_true_iff,!orb_true_iff,Nat.eqb_eq,Nat.leb_le,
    (@hit_ok _ _ _ _ same),<-test,(@zero_ok h k u f g pos high logged same),
    (@paths h k (h+k) u f ltac:(lia) logged),(@PeakSpectrum.total h k u wf),
    (@PeakSpectrum.partial h k u wf high),(@GuardRank.reach h k u wf).
  destruct (Nat.eq_dec (val [] u) 0) as [zero|ne];[rewrite (@SignalRoute.exact h k u wf zero),rt|].
  all:unfold hit;tauto.
Qed.

Theorem heavy h k : 0<h -> 0<k ->
  exists a:nat->machine (amount h k+2),forall u,vlevel_wf (width h k) u ->
    bcut h k<val (point h) u -> (run (a (val (point h) u)) u=true <-> total h k u).
Proof.
  intros pos out. pose proof (@margin h k pos out). pose proof (double k).
  set (n:=amount h k-2*k).
  replace (amount h k+2) with (S (S (twice k+n))) by (unfold n;lia).
  exists (fun m=>query [] (fun z=>query (line h k k (S m)) (fun t=>
    gather h k (h+k) k (fun f=>fill n (low h k f) (fun _=>0) (decide h k m z t f))))).
  intros u wf high. cbn [run]. set (m:=val (point h) u).
  set (p:=decide h k m (val [] u) (val (line h k k (S m)) u)).
  destruct (gathered h k (h+k) k (fun f=>fill n (low h k f) (fun _=>0) (p f)) u)
    as [f [eq logged]]. rewrite eq.
  assert (len:length (low h k f)<=n).
  { pose proof (@price h k (h+k) f _ _ (@all_fit h k pos)) as le.
    unfold indices in le. rewrite length_seq,MarkerCount.count in le.
    unfold low,indices,n,amount;lia. }
  destruct (@filled n (low h k f) (fun _=>0) (p f) u len) as [g [e [same _]]].
  rewrite e. exact (@heavy_test h k u f g pos wf high logged same).
Qed.

Print Assumptions heavy_test.
Print Assumptions heavy.
