(** Detecting the pulse deletion and detecting each strict winner
    consume pairwise disjoint queries, at arbitrary heights. *)
(** The complete numerical spectrum has only four shapes. Escape
    remains a separate condition even when all numerical ranks hold. *)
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

Definition seen h k t xs := val xs (change h k t)<>val xs (ref h k).

Lemma region h k b w i xs : seen h k (b,(w,i)) xs ->
  let d:=if b then width h k else h in
  (if b then val xs (outside h k)<>0 else val xs (outside h k)=0) /\
  code d xs=w /\ val xs (other d i)<val xs (peak d).
Proof.
  unfold seen,ref,GuardDrop.drop,change. cbn [vlevel_eval]. intro diff.
  destruct b;cbv zeta;split.
  - intro off. rewrite off in diff. now apply diff.
  - apply changed_iff. intro eq. apply diff. now rewrite eq.
  - destruct (Nat.eq_dec (val xs (outside h k)) 0) as [yes|no];[assumption|].
    pose proof (@MarkerRepair.cheaper h k xs no). pose proof (WinnerErase.falls h w i xs).
    unfold vlevel_imax_nat in diff. destruct (val xs (outside h k));lia.
  - apply changed_iff. intro eq. apply diff. now rewrite eq.
Qed.

Lemma same h k t t' xs : seen h k t xs -> seen h k t' xs -> t=t'.
Proof.
  destruct t as [b [w i]], t' as [c [v j]]. intros left right.
  apply region in left as [a [code1 hi]]. apply region in right as [b' [code2 hj]].
  destruct b,c;try contradiction;
    subst;pose proof (WinnerLower.unique hi hj);congruence.
Qed.

Lemma spare h k t xs : seen h k t xs ->
  val xs (GuardDrop.drop h k)=val xs (ref h k).
Proof.
  pose proof (below h k t xs).
  destruct t as [b [w i]]. unfold seen,change,ref in *. cbn [vlevel_eval] in *. lia.
Qed.

Lemma count h k qs :
  (exists ys, In ys qs /\ val ys (GuardDrop.drop h k)<>val ys (ref h k)) ->
  (forall t, In t (PeakCount.tickets h k) -> exists xs, In xs qs /\ seen h k t xs) ->
  S (PeakCount.price h k) <= length qs.
Proof.
  intros (ys & mem & diff) all.
  apply in_split in mem as [l [r ->]].
  assert (room : length (PeakCount.tickets h k)<=length (l++r)).
  { apply (@WinnerCount.pack _ _ (seen h k) _ (PeakCount.distinct h k)).
    - intros t t' xs _ _ a b. exact (same a b).
    - intros t hit. destruct (all t hit) as [xs [inside changed]].
      exists xs. split;[|assumption]. rewrite in_app_iff in inside |- *. cbn [In] in inside.
      destruct inside as [a|[<-|b]];[auto| |auto].
      exfalso. exact (diff (spare changed)). }
  rewrite PeakCount.count,length_app in room. rewrite length_app. cbn [length].
  lia.
Qed.

Print Assumptions region.
Print Assumptions same.
Print Assumptions spare.
Print Assumptions count.
