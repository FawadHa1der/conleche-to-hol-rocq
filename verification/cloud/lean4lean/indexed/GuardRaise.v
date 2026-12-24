(** Raising the minimum input to one blocks the zero cut in either
    target. For the unshifted repairs, positivity is preserved on the
    entire positive region of the baseline. *)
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

From Joint Require MarkerLower GuardDrop.

Definition shift u := VLMax (VLSucc VLZero) u.

Lemma scoped d u : vlevel_wf d u -> vlevel_wf d (shift u).
Proof. intro wf. split;[exact I|exact wf]. Qed.

Lemma unchanged u xs : 0<val xs u -> val xs (shift u)=val xs u.
Proof. unfold shift. cbn [vlevel_eval]. lia. Qed.

Theorem fails h k u P : WindowExactLower.goal h k P ->
  vlevel_wf (width h k) u ->
  ~ P (env (h+k) (shift u) (MarkerWorld.out h k)).
Proof.
  intros choice wf. unfold env.
  pose proof (@valid_one (h+k) (shift u) (MarkerWorld.out h k) (scoped wf)
    (proj2 (proj2 (proj2 (MarkerWorld.formed_all h k [] 0))))) as ok.
  assert (no : ~ crosses (fun _ => shift u) [(nameF,MarkerWorld.out h k)] 0).
  { intros (n & v & xs & _ & lo & _).
    change (Nat.max 1 (val xs u)<=0) in lo. lia. }
  destruct choice as [->| ->];cbv beta.
  - rewrite (collapse_exact ok). unfold totalb.
    rewrite andb_true_iff,(all_spec ok). intros [yes _]. exact (no (yes 0)).
  - rewrite (rank_exact ok). intro yes. apply no,yes. lia.
Qed.

Lemma old h k t xs : 0<h ->
  0<val xs (MarkerWorld.base h k) ->
  0<val xs (MarkerModel.variant h k t).
Proof.
  intros _ live. destruct t as [[] [w i]].
  - unfold MarkerModel.variant,MarkerWorld.outer,MarkerWorld.base,
      WindowWorld.change,WindowWorld.base,wrap in *.
    cbn [vlevel_eval] in *. unfold vlevel_imax_nat in *.
    destruct (val xs (outside h k));lia.
  - unfold MarkerModel.variant,MarkerWorld.inner,MarkerWorld.base,
      reference,edit in *.
    cbn [vlevel_eval] in *. unfold vlevel_imax_nat in *.
    destruct (val xs (peak h));lia.
Qed.

Lemma extra h k xs : 0<h ->
  0<val xs (MarkerWorld.base h k) ->
  0<val xs (GuardDrop.drop h k).
Proof.
  intros pos live.
  destruct (Nat.eq_dec (val xs (GuardDrop.drop h k)) (val xs (MarkerWorld.base h k)))
    as [same|diff];[now rewrite same|].
  pose proof (@GuardDrop.full h k xs diff) as mask.
  pose proof (proj2 (proj1 (SupportWeight.signal h xs VLZero) mask) pos) as high.
  pose proof (GuardDrop.covers h xs) as bound.
  unfold GuardDrop.drop. cbn [vlevel_eval]. lia.
Qed.

Print Assumptions scoped.
Print Assumptions unchanged.
Print Assumptions fails.
Print Assumptions old.
Print Assumptions extra.
