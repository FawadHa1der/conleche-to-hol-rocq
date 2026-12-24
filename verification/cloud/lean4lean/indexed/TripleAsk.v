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

Definition asks h k d f js ts :=
  map (row d) (rest h k js ts) ++ map (choice h k d f) js.
Definition paid d (f:book) js := existsb (fun j=>fst (f j)<=?S (S d)) js.
Definition found d qs u := exists x,In x qs /\ val x u<=S (S d).
Definition wins d ts u := exists t,In t ts /\ val (row d t) u<=S (S d).

Lemma price h k d f js ts : fits h k js ts ->
  2*length js + length (asks h k d f js ts)<=length ts.
Proof. intro fit. unfold asks. rewrite length_app,!length_map. pose proof (count fit). lia. Qed.

Lemma block_ok h k d u f j : 0<d -> j<k -> read h k d u f k ->
  (wins d (block h k j) u <->
   (fst (f j)<=?S (S d))=true \/ val (choice h k d f j) u<=S (S d)).
Proof.
  intros pos lt ok. rewrite Nat.leb_le,(proj2 (@joint h k d u f j pos lt ok)),
    (proj1 (ok j lt)). unfold anchor.
  split.
  - intros [t [[<-|[<-|[<-|[]]]] cheap]];tauto.
  - intros [cheap|[cheap|cheap]];[exists (solo h k j)|exists (pulsewin h k j)|exists (sidewin h k j)];
      split; first [assumption|cbn [block In];tauto].
Qed.

Lemma exchange h k d u f js ts : 0<d -> fits h k js ts -> read h k d u f k ->
  (wins d ts u <-> paid d f js=true \/ found d (asks h k d f js ts) u).
Proof.
  intros pos [[_ ok] [_ sub]] logged. unfold paid,asks. rewrite existsb_exists.
  assert (lift:forall j,In j js -> wins d (block h k j) u -> wins d ts u).
  { intros j m [t [one cheap]]. exists t. split;[apply sub,in_flat_map;now exists j|assumption]. }
  split.
  - intros [t [mem cheap]]. destruct (in_dec PeakSplit.eqtag t (blocks h k js)) as [hit|miss].
    + apply in_flat_map in hit as [j [m one]].
      destruct (proj1 (@block_ok h k d u f j pos (ok j m) logged) (ex_intro _ t (conj one cheap))).
      * left;now exists j.
      * right;exists (choice h k d f j);split;[apply in_or_app;right;now apply in_map|assumption].
    + right;exists (row d t). split;[apply in_or_app;left;apply in_map,inside;tauto|assumption].
  - intros [[j [m yes]]|[x [mem cheap]]].
    + apply (lift j m),(@block_ok h k d u f j pos (ok j m) logged);auto.
    + apply in_app_iff in mem as [old|picked].
      * apply in_map_iff in old as [t [<- rem]]. exists t. apply inside in rem;tauto.
      * apply in_map_iff in picked as [j [<- m]].
        apply (lift j m),(@block_ok h k d u f j pos (ok j m) logged);auto.
Qed.

Print Assumptions price.
Print Assumptions block_ok.
Print Assumptions exchange.
