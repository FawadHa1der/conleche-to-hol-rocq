(** Add the signal to the floor-deleted input. This has the bounded
    selector equalities through U+2, but cannot cross U+2 itself. *)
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
From Joint Require GuardDrop GuardBound GuardCover GuardLimit GuardBudget GuardRaise.
From Joint Require GuardSignal GuardRank GuardRay.

Definition block h k := VLMax (GuardDrop.drop h k) (VLParam (h+k)).

Lemma scoped h k : vlevel_wf (width h k) (block h k).
Proof. split;[apply GuardDrop.scoped|]. unfold width. cbn. lia. Qed.

Lemma floor h k : 0<h -> val [] (block h k)=0.
Proof.
  intro pos. pose proof (GuardDrop.below h k []) as le.
  rewrite MarkerWorld.low in le by assumption.
  unfold block. cbn [vlevel_eval]. rewrite nth_overflow by (cbn;lia). lia.
Qed.

Lemma reached h k : 0<h -> GuardRank.rank h k (env (h+k) (block h k) (out h k)).
Proof.
  intro pos. apply (@GuardRank.reach h k _ (scoped h k)).
  split;[now apply floor|]. exists (GuardLimit.point h).
  destruct (GuardDrop.repair h k) as [lo hi]. split;[|assumption].
  unfold block. cbn [vlevel_eval]. rewrite nth_overflow by (rewrite GuardLimit.point_eq,repeat_length;lia).
  lia.
Qed.

Lemma ceiling h k xs :
  val xs (out h k) <= Nat.max (S (S (width h k))) (val xs (block h k)).
Proof.
  pose proof (WindowGuard.cap h xs (VLParam (h+k))) as sig.
  pose proof (WindowGuard.cap h xs (strat_numeral (S (S (width h k))))) as high.
  rewrite strat_numeral_eval in high.
  pose proof (GuardDrop.covers h xs).
  unfold block,GuardDrop.drop,out,WindowWorld.out,WindowWorld.base,wrap,WindowWorld.floor.
  cbn [vlevel_eval]. rewrite strat_numeral_eval. cbn [vlevel_eval] in sig. lia.
Qed.

Lemma absent h k :
  ~crosses (fun _=>block h k) [(nameF,out h k)] (S (S (width h k))).
Proof.
  intros (n & v & xs & [eq|[]] & lo & hi). injection eq as <- <-.
  pose proof (ceiling h k xs). lia.
Qed.

Theorem spectrum h k n : 0<h ->
  (at_number (env (h+k) (block h k) (out h k)) n <-> n<=S (S (width h k))).
Proof.
  intro pos. pose proof (@valid_one (h+k) (block h k) (out h k) (scoped h k)
    (proj2 (proj2 (proj2 (formed_all h k [] 0))))) as ok.
  pose proof (@reached h k pos) as top. unfold GuardRank.rank,env in *.
  rewrite (rank_exact ok) in top |- *. split.
  - intro yes. destruct (le_dec n (S (S (width h k))));[assumption|].
    exfalso. apply (@absent h k),yes. lia.
  - intros room b lt. apply top. lia.
Qed.

Theorem finite h k : ~collapsed (env (h+k) (block h k) (out h k)).
Proof.
  pose proof (@valid_one (h+k) (block h k) (out h k) (scoped h k)
    (proj2 (proj2 (proj2 (formed_all h k [] 0))))) as ok.
  unfold env. rewrite (collapse_exact ok). unfold totalb.
  rewrite andb_true_iff,(all_spec ok). intros [yes _]. exact (@absent h k (yes _)).
Qed.

Theorem charged h k : ~GuardRay.light h k (block h k).
Proof.
  unfold GuardRay.light,block. cbn [vlevel_eval]. rewrite GuardSignal.blocks,Nat.eqb_refl.
  destruct (Nat.ltb_spec (h+k) h);lia.
Qed.

Print Assumptions scoped.
Print Assumptions reached.
Print Assumptions ceiling.
Print Assumptions spectrum.
Print Assumptions finite.
Print Assumptions charged.
