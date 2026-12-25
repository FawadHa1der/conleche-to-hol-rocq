(** In round one every active outside probe survives the deletion
    used for the adaptive lower bound. This gives a restriction on
    the first list itself, independent of every later reply. *)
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
From Joint Require PairForce PairForceCount PhaseSerial PeakStatic.
Local Abbreviation answer := PeakStatic.answer.

Lemma path n xs f u : length xs<=n ->
  exists tail,transcript (PhaseSerial.stage n xs f) u=xs++tail.
Proof.
  revert xs f. induction n as [|n ih];intros [|x xs] f le;
    cbn [length] in le;try lia;try (eexists;reflexivity).
  cbn [PhaseSerial.stage transcript]. destruct (ih xs (fun i rs=>f i (val x u::rs))
    ltac:(lia)) as [tail eq]. exists tail. now rewrite eq.
Qed.

Lemma prefix n xs f u (p:list nat->bool) :
  length xs<n -> (forall x,p x=true -> 0<val x u) ->
  length (filter p xs)<=length (filter p (GuardBudget.probes (PhaseSerial.stage n xs f) u)).
Proof.
  revert xs f. induction n as [|n ih];intros [|x xs] f le live;cbn [length] in le;try lia;
    try (apply Nat.le_0_l).
  cbn [PhaseSerial.stage GuardBudget.probes filter].
  destruct (Nat.eqb_spec (val x u) 0) as [off|on].
  - assert (none:p x=false) by (destruct (p x) eqn:b;[pose proof (live x b);lia|reflexivity]).
    rewrite none. destruct (@path n xs (fun i rs=>f i (val x u::rs)) u ltac:(lia)) as [tail eq].
    rewrite eq,filter_app,length_app. lia.
  - specialize (ih xs (fun i rs=>f i (val x u::rs)) ltac:(lia) live).
    destruct n;[lia|]. cbn [filter]. destruct (p x);cbn [length];lia.
Qed.

Lemma active h k j x : j<k -> PairForceCount.extra h k j x=true ->
  0<val x (PairForce.hard h k j).
Proof.
  intros lt charged. unfold PairForceCount.extra in charged.
  rewrite orb_true_iff,andb_true_iff,!Nat.ltb_lt in charged.
  pose proof (@outer_lower h k x j lt).
  unfold PairForce.hard,OutsideHigh.cover. cbn [vlevel_eval].
  unfold vlevel_imax_nat. destruct (val x (outside h k));lia.
Qed.

Theorem first k j D n (xs:list (list nat)) (ys:list nat->list (list nat))
  (read:list nat->list nat->bool) :
  j<k -> ccut 1 k<=D -> n<=amount 1 k+2 ->
  (forall rs,length xs+length (ys rs)<=n) ->
  (forall u,vlevel_wf (width 1 k) u -> depth u<=D ->
    let rs:=answer xs u in (read rs (answer (ys rs) u)=true <-> total 1 k u)) ->
  length (filter (PairForceCount.extra 1 k j) xs)<=2.
Proof.
  intros lt deep optimal size ok.
  assert (proper:length xs<n).
  { destruct (lt_dec (length xs) n);[assumption|]. exfalso.
    assert (works:FlatList.works 1 k D xs (fun rs=>read rs [])).
    { intros u wf dep. specialize (ok u wf dep). cbv zeta in ok.
      specialize (size (answer xs u)).
      destruct (ys (answer xs u));[exact ok|cbn [length] in size;lia]. }
    pose proof (@DeepLower.lower 1 k D xs _ ltac:(lia) ltac:(lia) ltac:(lia) works).
    specialize (size []). lia. }
  set (f:=fun (i:nat) (rs:list nat)=>PhaseSerial.stage i (ys rs)
    (fun m ss=>PeakMachine.ignore m (read rs ss))).
  assert (correct:DepthTotal.bounded 1 k D (PhaseSerial.stage n xs f)).
  { intros u wf dep. unfold f. rewrite PhaseSerial.plays by lia.
    rewrite PhaseSerial.plays by (specialize (size (answer xs u));lia).
    rewrite PeakMachine.ignored. exact (ok u wf dep). }
  eapply Nat.le_trans;[apply (@prefix n xs f (PairForce.hard 1 k j) _
    proper (fun x=>@active 1 k j x lt))|].
  exact (@PairForceCount.tight k j D n _ lt deep correct optimal).
Qed.

Print Assumptions path.
Print Assumptions prefix.
Print Assumptions active.
Print Assumptions first.
