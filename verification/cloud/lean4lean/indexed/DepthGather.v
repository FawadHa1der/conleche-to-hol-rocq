(** The side questions form a fixed batch. The next question
    depends only on whether that batch contains a free side. *)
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

From Joint Require TripleHeavy TripleShort.
From Joint Require Import FilterLight.
Local Abbreviation spare := TripleShort.spare.

From Joint Require TripleLight PeakStatic PeakStaticTwo PeakStaticCost.
Local Abbreviation solves := PeakLower.solves.

From Joint Require TripleTotal.

From Joint Require DepthRay.

Fixpoint gather h k q n {r} (finish:(nat->nat)->machine r) : machine (n+r) :=
  match n with
  | 0=>finish (fun _=>0)
  | S i=>query (line h k i q) (fun v=>gather h k q i
      (fun f=>finish (fun j=>if j=?i then v else f j)))
  end.

Lemma gathered h k q n r (finish:(nat->nat)->machine r) u :
  exists f,run (gather h k q n finish) u=run (finish f) u /\
    forall j,j<n -> f j=val (line h k j q) u.
Proof.
  revert finish. induction n as [|i ih];intro finish.
  - exists (fun _=>0). split;[reflexivity|intros j lt;lia].
  - cbn [gather run]. set (v:=val (line h k i q) u).
    destruct (ih (fun f=>finish (fun j=>if j=?i then v else f j))) as [f [eq read]].
    exists (fun j=>if j=?i then v else f j). split;[exact eq|].
    intros j lt. destruct (Nat.eqb_spec j i);[subst;reflexivity|apply read;lia].
Qed.

Definition first k q (f:nat->nat) := find (fun j=>f j<?q) (indices k).

Lemma picked h k q u f i :
  (forall j,j<k -> f j=val (line h k j q) u) -> first k q f=Some i ->
  i<k /\ route h k i u /\ f i=val (line h k i 0) u.
Proof.
  intros read pick. apply find_some in pick as [m low]. apply in_seq in m.
  assert (lt:i<k) by lia. rewrite read,Nat.ltb_lt in low by assumption.
  split;[assumption|]. rewrite read by assumption. now apply DepthRay.free.
Qed.

Lemma missed h k q u f : DepthRay.safe h k q u ->
  (forall j,j<k -> f j=val (line h k j q) u) -> first k q f=None ->
  q<=val (line h k k q) u -> ~routes h k u.
Proof.
  intros safe read miss top [j [le free]].
  apply (@DepthRay.price h k _ _ u le safe) in free.
  destruct (Nat.eq_dec j k) as [->|ne];[lia|]. unfold first in miss.
  pose proof (find_none _ _ miss j ltac:(apply in_seq;lia)) as high.
  cbv beta in high. rewrite Nat.ltb_ge,read in high by lia. lia.
Qed.

Print Assumptions gathered.
Print Assumptions picked.
Print Assumptions missed.
