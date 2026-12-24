(** Retain the reference price on the marker coordinates even when
    the outside coordinates vanish. Either component may be edited
    on its own. The one missing cut and the escape witness survive. *)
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

From Joint Require WindowLower.

Definition base h k := VLMax (WindowWorld.base h k) (reference h).
Definition out h k := VLMax (WindowWorld.out h k) (reference h).
Definition outer h k w i := VLMax (WindowWorld.change h k w i) (reference h).
Definition inner h k w i := VLMax (WindowWorld.base h k) (edit h w i).

Lemma gap_outer h k w i xs : val xs (outer h k w i) <= val xs (base h k).
Proof.
  unfold outer,base. cbn [vlevel_eval]. pose proof (WindowWorld.gap0 h k w i xs). lia.
Qed.

Lemma gap_inner h k w i xs : val xs (inner h k w i) <= val xs (base h k).
Proof.
  unfold inner,base. cbn [vlevel_eval]. pose proof (falls h w i xs). lia.
Qed.

Lemma formed_all h k w i :
  vlevel_wf (width h k) (base h k) /\
  vlevel_wf (width h k) (outer h k w i) /\
  vlevel_wf (width h k) (inner h k w i) /\
  vlevel_wf (width h k) (out h k).
Proof.
  destruct (WindowLower.formed_all h k w i) as [b [c o]].
  destruct (WindowLower.prices h w i) as [r e].
  assert (le : h <= width h k) by (unfold width;lia).
  pose proof (vlevel_wf_mono _ le r) as r'.
  pose proof (vlevel_wf_mono _ le e) as e'.
  exact (conj (conj b r') (conj (conj c r') (conj (conj b e') (conj o r')))).
Qed.

Lemma misses h k xs : ~leap (base h k) (out h k) (S (width h k)) xs.
Proof.
  intros [lo hi]. apply (@WindowWorld.misses h k xs).
  unfold base,out in *. cbn [vlevel_eval] in *. split;lia.
Qed.

Lemma low h k : 0 < h -> val [] (base h k) = 0.
Proof.
  intro pos. unfold base. cbn [vlevel_eval]. rewrite WindowWorld.low by assumption.
  assert (zero : val [] (peak h) = 0).
  { clear pos. induction h;[reflexivity|]. cbn [peak vlevel_eval].
    rewrite nth_overflow by (cbn;lia). lia. }
  unfold reference. cbn [vlevel_eval]. rewrite zero. reflexivity.
Qed.

Lemma rises h k t : exists xs, val xs (base h k) <= S (S (width h k)) /\ t <= val xs (out h k).
Proof.
  set (w := repeat false k ++ repeat true h).
  set (xs := SupportLadder.slots w 1 ++ [t]). exists xs.
  assert (len : length w = h+k) by (unfold w;rewrite length_app,!repeat_length;lia).
  destruct (SupportLadder.assignment w (le_n _) [t]) as [eq [le _]].
  fold xs in eq,le. rewrite len in eq,le.
  destruct (split_mask h k xs) as [r [lr [code0 quiet]]].
  rewrite eq in code0. unfold w in code0.
  assert (first : r = repeat false k).
  { apply (f_equal (firstn k)) in code0.
    rewrite !firstn_app,lr,repeat_length,!Nat.sub_diag in code0.
    rewrite (firstn_all2 r), (firstn_all2 (repeat false k)) in code0 by (rewrite ?lr,?repeat_length;lia).
    cbn in code0. now rewrite !app_nil_r in code0. }
  subst r. apply app_inv_head in code0. symmetry in code0.
  pose proof (proj1 (proj1 (signal h xs (VLParam (h+k))) code0)) as up.
  assert (last : val xs (VLParam (h+k)) = t).
  { unfold xs. cbn [vlevel_eval]. replace (h+k) with (length (SupportLadder.slots w 1)) at 1
      by now rewrite SupportLadder.width_slots. apply nth_middle. }
  assert (marker : val xs (reference h) <= S (S h)).
  { unfold reference. cbn [vlevel_eval].
    rewrite SupportLadder.price,code0,SupportLadder.full.
    pose proof (@peak_le h (h+k) xs ltac:(lia)).
    unfold vlevel_imax_nat. destruct (val xs (peak h));lia. }
  split.
  - unfold base,WindowWorld.base,wrap,floor. cbn [vlevel_eval]. rewrite (proj1 quiet eq_refl).
    pose proof (cap h xs (strat_numeral (S (S (width h k))))) as m.
    rewrite strat_numeral_eval in m.
    pose proof (@peak_le h (h+k) xs ltac:(lia)). cbn [vlevel_imax_nat]. unfold width in *. lia.
  - unfold out,WindowWorld.out. cbn [vlevel_eval]. lia.
Qed.

Lemma critical h k u : 0 < h -> vlevel_wf (width h k) u ->
  (forall xs, val xs u <= val xs (base h k)) ->
  let E := env (h+k) u (out h k) in
  (collapsed E <-> exists xs, leap u (out h k) (S (width h k)) xs) /\
  (at_number E (S (S (width h k))) <-> exists xs, leap u (out h k) (S (width h k)) xs).
Proof.
  intros pos wu le. cbv zeta. unfold env.
  pose proof (@valid_one (h+k) u (out h k) wu (proj2 (proj2 (proj2 (formed_all h k [] 0))))) as ok.
  assert (escape : exists n v xs, In (n,v) [(nameF,out h k)] /\ gap u v xs).
  { destruct (rises h k (S (S (S (width h k)) + depth (out h k)))) as [xs [lo hi]].
    exists nameF,(out h k),xs. split;[now left|]. unfold gap. specialize (le xs). lia. }
  assert (all : (exists xs, leap u (out h k) (S (width h k)) xs) ->
      forall b, crosses (fun _ => u) [(nameF,out h k)] b).
  { intros [xs cut] b. destruct (Nat.lt_trichotomy b (S (width h k))) as [lt|[->|gt]].
    - exists nameF,(out h k),[]. split;[now left|]. split.
      + pose proof (@low h k pos). specialize (le []). lia.
      + unfold out,WindowWorld.out. cbn [vlevel_eval]. rewrite strat_numeral_eval. lia.
    - exists nameF,(out h k),xs. now split;[left|].
    - destruct (rises h k (S b)) as [ys [lo hi]].
      exists nameF,(out h k),ys. split;[now left|]. specialize (le ys). split;lia. }
  assert (one : crosses (fun _ => u) [(nameF,out h k)] (S (width h k)) ->
      exists xs, leap u (out h k) (S (width h k)) xs).
  { intros (n & v & xs & [eq|[]] & cut). injection eq as <- <-. eauto. }
  rewrite (rank_exact ok),(collapse_exact ok). unfold totalb.
  rewrite andb_true_iff,(all_spec ok),(escape_spec ok). split;split.
  - intros [a _]. apply one,a.
  - intro a. split;[apply all,a|exact escape].
  - intro a. apply one,a. lia.
  - intros a b _. apply all,a.
Qed.

Print Assumptions gap_outer.
Print Assumptions gap_inner.
Print Assumptions formed_all.
Print Assumptions misses.
Print Assumptions low.
Print Assumptions rises.
Print Assumptions critical.
