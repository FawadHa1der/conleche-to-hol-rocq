(** Select one price before comparing paths. For each of the
    finitely many edits, cap the signal on its unpriced path. The
    first full-marker observation on the priced path must still
    occur on that unpriced path. *)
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

From Joint Require FilterLight FilterHeavy FilterTotal LastPath.
Local Abbreviation ref := MarkerWorld.base.
Local Abbreviation edit := MarkerModel.variant.
Local Abbreviation list_all := MarkerCount.tickets.

From Joint Require Import LastPrice.

From Joint Require LastSignal.


Definition level h k t C := lift h C (edit h k t).

Lemma limit h k n (a:machine n) ts : exists C,ccut h k<=C /\
  forall t,In t ts -> forall x,In x (transcript a (edit h k t)) -> nth (h+k) x 0<=C.
Proof.
  assert (each:forall qs:list (list nat),exists m,forall x,In x qs -> nth (h+k) x 0<=m).
  { induction qs as [|x qs [m hi]];[exists 0;intros y []|].
    exists (Nat.max m (nth (h+k) x 0)). intros y [<-|hit];[lia|specialize (hi y hit);lia]. }
  induction ts as [|t ts [c [big ok]]];[exists (ccut h k);split;[lia|intros t []]|].
  destruct (each (transcript a (edit h k t))) as [m high].
  exists (Nat.max c m). split;[lia|]. intros u [<-|mem] x hit.
  - specialize (high x hit). lia.
  - specialize (ok u mem x hit). lia.
Qed.

Lemma opening h k n (a:machine n) t C :
  (exists x,In x (transcript a (level h k t C)) /\ full h x) ->
  exists x,In x (transcript a (level h k t C)) /\ full h x /\
    In x (transcript a (edit h k t)).
Proof.
  induction a as [b|n x next ih];[intros [y [[] _]]|]. cbn [transcript].
  destruct (list_eq_dec Bool.bool_dec (code h x) (repeat true h)) as [yes|ne].
  - intro. exists x. split;[now left|]. split;[assumption|now left].
  - assert (eq:val x (level h k t C)=val x (edit h k t)) by (apply stable;assumption).
    rewrite eq. intros [y [[<-|mem] on]];[contradiction|].
    destruct (ih _ (ex_intro _ y (conj mem on))) as (z & m & lit & both).
    exists z. split;[now right|]. split;[assumption|now right].
Qed.

Lemma stop_signal h k n (a:machine n) t C :
  PeakLower.solves h k (total h k) a -> In t (list_all h k) ->
  run a (level h k t C)=true ->
  exists y,In y (transcript a (level h k t C)) /\ full h y /\ C<nth (h+k) y 0.
Proof.
  intros ok mem yes. destruct (@LastSignal.sealed h k t C mem) as [wf no].
  assert (bad:run a (block h k (level h k t C))<>true) by (intro hit;apply no;now apply (ok _ wf)).
  destruct (@HiddenCount.separate n a (level h k t C) (block h k (level h k t C))
    ltac:(congruence)) as (y & my & ne).
  exists y. split;[assumption|exact (@LastPrice.different h k t C y ne)].
Qed.

Lemma start_zero h k n (a:machine n) t C :
  0<h -> PeakLower.solves h k (total h k) a -> In t (list_all h k) ->
  run a (level h k t C)=true ->
  exists z,In z (transcript a (level h k t C)) /\ val z (ref h k)=0.
Proof.
  intros pos ok mem yes. pose proof (@LastPrice.wf h k t C mem) as wf.
  pose proof (@GuardRaise.fails h k (level h k t C) collapsed (or_introl eq_refl) wf) as no.
  assert (bad:run a (GuardRaise.shift (level h k t C))<>true)
    by (intro hit;apply no;now apply (ok _ (GuardRaise.scoped wf))).
  destruct (@HiddenCount.separate n a (level h k t C) (GuardRaise.shift (level h k t C))
    ltac:(congruence)) as (z & mz & diff).
  exists z. split;[assumption|]. destruct (Nat.eq_dec (val z (ref h k)) 0);[assumption|].
  exfalso. apply diff,GuardRaise.unchanged. unfold level,lift. cbn [vlevel_eval].
  pose proof (@GuardRaise.old h k t z pos ltac:(lia)). lia.
Qed.

Print Assumptions limit.
Print Assumptions opening.
Print Assumptions stop_signal.
Print Assumptions start_zero.
