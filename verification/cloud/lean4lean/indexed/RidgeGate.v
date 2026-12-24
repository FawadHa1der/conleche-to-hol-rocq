(** A floor of depth b that still exceeds b when every marker is
    live. The first marker provides the missing successor for free.
    Outside the full mask the change is invisible. *)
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

From Joint Require PeakMachine.
Local Abbreviation total := PeakMachine.total.
Local Unset Lia Cache.
From Joint Require DepthFloor DepthTotal.

Fixpoint raise_first n :=
  match n with 0 => VLParam 0 | S i => VLSucc (raise_first i) end.

Definition ridge h k := gate h (raise_first (bcut h k)).

Lemma first_eval n xs : val xs (raise_first n)=n+nth 0 xs 0.
Proof. induction n;[reflexivity|]. cbn [raise_first vlevel_eval]. now rewrite IHn. Qed.

Lemma first_depth n : depth (raise_first n)=n.
Proof. induction n;cbn [raise_first depth];congruence. Qed.

Lemma scoped h k : vlevel_wf (width h k) (ridge h k).
Proof.
  assert (ok:forall n,vlevel_wf (width h k) (raise_first n)).
  { induction n;[exact (Nat.lt_0_succ _)|assumption]. }
  exact (proj2 (proj2 (@SupportWeight.formed (width h k) h _ ltac:(unfold width;lia) (ok (bcut h k))))).
Qed.

Lemma missing h k xs : code h xs<>repeat true h ->
  val xs (ridge h k)=val xs (floor h k).
Proof. intro ne. apply WindowGuard.closed,ne. Qed.

Lemma monotone d xs x y : val xs x<=val xs y -> val xs (gate d x)<=val xs (gate d y).
Proof.
  intro le. induction d as [|d ih];[exact le|].
  cbn [gate vlevel_eval]. unfold vlevel_imax_nat. destruct (nth d xs 0);lia.
Qed.

Lemma covers h k xs : 0<h -> val xs (floor h k)<=val xs (ridge h k).
Proof.
  intro pos. destruct (list_eq_dec Bool.bool_dec (code h xs) (repeat true h)) as [full|ne].
  - pose proof (proj1 (GuardLimit.full h xs) full 0 pos).
    assert (le:val xs (strat_numeral (ccut h k))<=val xs (raise_first (bcut h k))).
    { rewrite strat_numeral_eval,first_eval. lia. }
    exact (@monotone h xs _ _ le).
  - now rewrite missing by assumption.
Qed.

Lemma ray h k t : 0<h ->
  val (GuardSignal.ray h k t) (ridge h k)=val (GuardSignal.ray h k t) (floor h k).
Proof.
  intro pos. assert (eq:val (GuardSignal.ray h k t) (raise_first (bcut h k))=
    val (GuardSignal.ray h k t) (strat_numeral (ccut h k))).
  { rewrite first_eval,strat_numeral_eval,GuardSignal.blocks. destruct (Nat.ltb_spec 0 h);lia. }
  apply Nat.le_antisymm;apply monotone;lia.
Qed.

Print Assumptions first_eval.
Print Assumptions first_depth.
Print Assumptions scoped.
Print Assumptions missing.
Print Assumptions monotone.
Print Assumptions covers.
Print Assumptions ray.
