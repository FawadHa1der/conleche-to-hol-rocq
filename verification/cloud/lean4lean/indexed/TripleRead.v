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

Definition book := nat -> nat * nat.
Definition anchor h k j d := row d (solo h k j).
Definition read h k d u (f:book) n := forall j,j<n ->
  fst (f j)=val (anchor h k j d) u /\
  snd (f j)=val (line h k j (SideGame.height d (fst (f j)))) u.

Fixpoint twice n := match n with 0=>0 | S i=>S (S (twice i)) end.
Lemma double n : twice n=2*n.
Proof. induction n;cbn;lia. Qed.

Fixpoint gather h k d n {r} (finish:book->machine r) : machine (twice n+r) :=
  match n with
  | 0=>finish (fun _=>(0,0))
  | S i=>query (anchor h k i d) (fun x=>
      query (line h k i (SideGame.height d x)) (fun z=>
      gather h k d i (fun f=>finish (fun j=>if j=?i then (x,z) else f j))))
  end.

Lemma gathered h k d n r (finish:book->machine r) u : exists f,
  run (gather h k d n finish) u=run (finish f) u /\ read h k d u f n.
Proof.
  revert finish. induction n as [|i ih];intro finish.
  - exists (fun _=>(0,0)). split;[reflexivity|intros j lt;lia].
  - cbn [gather run].
    set (x:=val (anchor h k i d) u). set (z:=val (line h k i (SideGame.height d x)) u).
    destruct (ih (fun f=>finish (fun j=>if j=?i then (x,z) else f j))) as [f [eq good]].
    exists (fun j=>if j=?i then (x,z) else f j). split;[exact eq|].
    intros j lt. destruct (Nat.eqb_spec j i) as [->|ne];[split;reflexivity|apply good;lia].
Qed.

Definition routeb d (f:book) j := snd (f j) <? SideGame.height d (fst (f j)).
Definition choice h k d (f:book) j :=
  SideGame.choose h k j d (row d (sidewin h k j))
    (SideGame.height d (fst (f j))) (snd (f j)).

Lemma joint h k d u f j : 0<d -> j<k -> read h k d u f k ->
  (routeb d f j=true <-> route h k j u) /\
  (val (choice h k d f j) u<=S (S d) <->
    val (row d (pulsewin h k j)) u<=S (S d) \/ val (row d (sidewin h k j)) u<=S (S d)).
Proof.
  intros pos lt ok. destruct (ok j lt) as [a b].
  unfold routeb,choice. rewrite Nat.ltb_lt,b,a,lit by assumption.
  exact (@SideGame.probe h k j d u (anchor h k j d) (row d (sidewin h k j))
    pos lt (@enabled h k j d lt _ (or_introl eq_refl) pos) (@rises h k j d lt pos)).
Qed.

Lemma free_value h k d u f j : j<k -> read h k d u f k -> route h k j u ->
  snd (f j)=val (axis (h+j)) u.
Proof.
  intros lt ok free. rewrite (proj2 (ok j lt)),(proj1 (constant _ _ _ _) free).
  now apply side_base.
Qed.

Print Assumptions double.
Print Assumptions gathered.
Print Assumptions joint.
Print Assumptions free_value.
