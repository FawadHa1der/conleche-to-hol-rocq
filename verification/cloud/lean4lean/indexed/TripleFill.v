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

Fixpoint fill (n:nat) (qs:list (list nat)) (f:oracle) (finish:oracle->bool) : machine n :=
  match n with
  | 0=>stop (finish f)
  | S r=>match qs with
    | []=>PeakMachine.ignore _ (finish f)
    | x::xs=>query x (fun z=>fill r xs
      (fun y=>if list_eq_dec Nat.eq_dec y x then z else f y) finish)
    end
  end.

Definition true_on u qs (g:oracle) := forall x,In x qs -> g x=val x u.
Lemma filled n qs f finish u : length qs<=n -> exists g,
  run (fill n qs f finish) u=finish g /\ true_on u qs g /\
    forall x, f x=val x u -> g x=val x u.
Proof.
  revert qs f. induction n as [|n ih];intros [|x xs] f le;cbn [length] in le.
  - exists f. unfold true_on. cbn [fill run In];intuition.
  - lia.
  - exists f. cbn [fill]. rewrite PeakMachine.ignored. unfold true_on. cbn [In];intuition.
  - cbn [fill run]. destruct (ih xs
      (fun y=>if list_eq_dec Nat.eq_dec y x then val x u else f y) ltac:(lia))
      as [g [eq [same keep]]]. exists g. split;[assumption|]. split.
    + intros y [<-|mem];[apply keep;destruct (list_eq_dec _ _ _);congruence|apply same;assumption].
    + intros y e. apply keep. destruct (list_eq_dec _ _ _);congruence.
Qed.

Definition hitb d qs (g:oracle) := existsb (fun x=>g x<=?S (S d)) qs.
Lemma hit_ok d qs u g : true_on u qs g -> (hitb d qs g=true <-> found d qs u).
Proof.
  intro same. unfold hitb. rewrite existsb_exists.
  split;intros [x [mem cheap]];exists x;split;try assumption.
  - rewrite same,Nat.leb_le in cheap by assumption. assumption.
  - now rewrite same,Nat.leb_le by assumption.
Qed.

Lemma margin h k : 0<h -> 0<k -> h+2*k<=amount h k.
Proof.
  intros pos out. unfold amount,WindowExactCount.charge. cbv zeta.
  assert (enough:forall i,i<=choices i).
  { unfold choices. intro i. enough (S i<=2^i) by lia. induction i;cbn [Nat.pow];lia. }
  assert (h<=choices h*choices k) by (pose proof (enough h);pose proof (enough k);nia).
  assert (2*k<=k*(choices k+1)) by (pose proof (enough k);nia).
  assert (2*k<=k*(choices k+1)*choices h) by (pose proof (enough h);nia). lia.
Qed.

Print Assumptions filled.
Print Assumptions hit_ok.
Print Assumptions margin.
