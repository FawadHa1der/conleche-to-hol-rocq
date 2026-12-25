(** In two rounds the complete list of probes depends only on the
    first replies. Therefore the first reply vector alone already
    identifies the hidden outside coordinate on this family. *)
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
From Joint Require Import SignalRoute FlatList.
From Joint Require SignalRouteGame PeakEdit PeakPack PeakRepair PeakBatch PeakCount PeakMachine
  FilterHit DeepLower DeepPoint DepthFloor OutsideLow.
From Joint Require OutsideHigh FilterBudget FilterCount DepthTotal.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation short := FilterBudget.short.
From Joint Require PairForce PairForceDistinct PhaseSerial PeakStatic.
Local Abbreviation answer := PeakStatic.answer.

Lemma stage n xs f u : length xs<=n ->
  transcript (PhaseSerial.stage n xs f) u=
    xs++transcript (f (n-length xs) (answer xs u)) u.
Proof.
  revert xs f. induction n as [|n ih];intros [|x xs] f le;
    cbn [length] in le;try lia;try reflexivity.
  cbn [PhaseSerial.stage transcript answer map app length Nat.sub]. f_equal.
  exact (ih xs (fun i rs=>f i (val x u::rs)) ltac:(lia)).
Qed.

Lemma pad n b u : transcript (PeakMachine.ignore n b) u=repeat [] n.
Proof. induction n;[reflexivity|]. cbn [PeakMachine.ignore transcript repeat]. now rewrite IHn. Qed.

Theorem injective k i j D n (xs:list (list nat)) (ys:list nat->list (list nat))
  (read:list nat->list nat->bool) :
  i<k -> j<k -> ccut 1 k<=D -> n<=amount 1 k+2 ->
  (forall rs,length xs+length (ys rs)<=n) ->
  (forall u,vlevel_wf (width 1 k) u -> depth u<=D ->
    let rs:=answer xs u in (read rs (answer (ys rs) u)=true <-> total 1 k u)) ->
  answer xs (PairForce.hard 1 k i)=answer xs (PairForce.hard 1 k j) -> i=j.
Proof.
  intros il jl deep optimal size ok same.
  assert (room:length xs<=n) by (specialize (size []);lia).
  set (f:=fun (r:nat) (rs:list nat)=>PhaseSerial.stage r (ys rs)
    (fun m ss=>PeakMachine.ignore m (read rs ss))).
  assert (correct:DepthTotal.bounded 1 k D (PhaseSerial.stage n xs f)).
  { intros u wf dep. unfold f. rewrite PhaseSerial.plays by lia.
    rewrite PhaseSerial.plays by (specialize (size (answer xs u));lia).
    rewrite PeakMachine.ignored. exact (ok u wf dep). }
  apply (@PairForceDistinct.distinct k i j D n _ il jl deep optimal correct).
  unfold f. rewrite !stage by (pose proof (size (answer xs (PairForce.hard 1 k i)));
    pose proof (size (answer xs (PairForce.hard 1 k j)));lia).
  now rewrite !pad,same.
Qed.

Print Assumptions stage.
Print Assumptions pad.
Print Assumptions injective.
