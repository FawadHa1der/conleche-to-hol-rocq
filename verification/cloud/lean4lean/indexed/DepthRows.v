(** A common probe height suffices for the winner test. The anchors
    can share the final batch with the selected rows. No anchor answer
    is needed to select them. Route detection is a separate question. *)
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

From Joint Require TripleShort TripleTotal.

Definition known h k q u (f:nat->nat) :=
  forall j,j<k -> f j=val (line h k j q) u.

Definition pick h k d q (f:nat->nat) j :=
  SideGame.choose h k j d (row d (sidewin h k j)) q (f j).

Definition rows h k d q (f:nat->nat) js ts : list (list nat) :=
  map (row d) (rest h k js ts) ++
  map (fun j=>anchor h k j d) js ++ map (pick h k d q f) js.

Lemma price h k d q f js ts : fits h k js ts ->
  length js+length (rows h k d q f js ts)<=length ts.
Proof.
  intro fit. unfold rows. rewrite !length_app,!length_map.
  pose proof (TriplePack.count fit). lia.
Qed.

(** If the high observation exceeds q+2 the signal winner fails.
    Otherwise, if the signal winner fails then the ray has equal values
    at 1 and d. The other winner dominates its value at 1 and fails too. *)
Lemma select_ok h k j d q u f : 0<d -> d<=q -> j<k -> known h k q u f ->
  (val (pick h k d q f j) u<=S (S d) <->
   val (row d (pulsewin h k j)) u<=S (S d) \/
   val (row d (sidewin h k j)) u<=S (S d)).
Proof.
  intros pos le lt seen. unfold pick,SideGame.choose. rewrite seen,lit by assumption.
  pose proof (@SideGame.ray h k j d u q pos le) as bounds.
  pose proof (@GuardLimit.monotone u _ _ (@rises h k j d lt pos)).
  unfold SideGame.span in bounds. destruct (Nat.leb_spec (val (line h k j q) u) (q+2));lia.
Qed.

Lemma replace_block h k j d q u f : 0<d -> d<=q -> j<k -> known h k q u f ->
  (wins d (block h k j) u <->
   val (anchor h k j d) u<=S (S d) \/ val (pick h k d q f j) u<=S (S d)).
Proof.
  intros pos le lt seen. rewrite (@select_ok h k j d q u f pos le lt seen).
  unfold anchor. split.
  - intros [t [[<-|[<-|[<-|[]]]] cheap]];tauto.
  - intros [cheap|[cheap|cheap]];[exists (solo h k j)|exists (pulsewin h k j)|exists (sidewin h k j)];
      split; first [assumption|cbn [block In];tauto].
Qed.

Lemma exchange h k d q u f js ts :
  0<d -> d<q -> fits h k js ts -> known h k q u f ->
  (wins d ts u <-> found d (rows h k d q f js ts) u).
Proof.
  intros pos gap [[_ ok] [_ sub]] seen.
  assert (one:forall j,In j js ->
    (wins d (block h k j) u <->
      val (anchor h k j d) u<=S (S d) \/ val (pick h k d q f j) u<=S (S d))).
  { intros j m. apply replace_block;[exact pos|lia|now apply ok|exact seen]. }
  assert (lift:forall j,In j js -> wins d (block h k j) u -> wins d ts u).
  { intros j m [t [mem cheap]]. exists t. split;[apply sub,in_flat_map;now exists j|exact cheap]. }
  unfold rows. split.
  - intros [t [mem cheap]]. destruct (in_dec PeakSplit.eqtag t (blocks h k js)) as [hit|miss].
    + apply in_flat_map in hit as [j [m selected]].
      destruct (proj1 (one j m) (ex_intro _ t (conj selected cheap))) as [a|b].
      * exists (anchor h k j d). split;[|exact a]. apply in_or_app;right.
        apply in_or_app;left. apply in_map_iff. now exists j.
      * exists (pick h k d q f j). split;[|exact b]. apply in_or_app;right.
        apply in_or_app;right. now apply in_map.
    + exists (row d t). split;[|exact cheap]. apply in_or_app;left. apply in_map,inside;tauto.
  - intros [x [mem cheap]]. rewrite !in_app_iff in mem.
    destruct mem as [old|[a|b]].
    + apply in_map_iff in old as [t [<- rem]]. exists t. apply inside in rem;tauto.
    + apply in_map_iff in a as [j [<- m]]. apply (lift j m),(one j m). now left.
    + apply in_map_iff in b as [j [<- m]]. apply (lift j m),(one j m). now right.
Qed.

Print Assumptions price.
Print Assumptions select_ok.
Print Assumptions replace_block.
Print Assumptions exchange.
