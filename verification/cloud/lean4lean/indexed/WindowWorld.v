(** A public output on 2h+1 parameters. Enable the old pricing
    rule whenever an outside slot is positive. The high signal is
    exposed on the complementary face with all marker slots active. *)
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

Definition floor h := gate h (strat_numeral (S (S (width h)))).
Definition wrap h u := VLMax (VLIMax u (outside h h)) (floor h).
Definition base h := wrap h (reference (width h)).
Definition change h w i := wrap h (edit (width h) w i).
Definition out h := VLMax (strat_numeral (S (width h)))
  (VLMax (base h) (gate h (VLParam (h+h)))).

Lemma gap0 h w i xs : val xs (change h w i) <= val xs (base h).
Proof.
  pose proof (falls (width h) w i xs).
  unfold base,change,wrap. cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (val xs (outside h h));lia.
Qed.

Lemma misses h xs : ~ leap (base h) (out h) (S (width h)) xs.
Proof.
  intros [lo hi]. unfold out in hi. cbn [vlevel_eval] in hi.
  rewrite strat_numeral_eval in hi. unfold base,wrap,floor in *. cbn [vlevel_eval] in *.
  destruct (list_eq_dec Bool.bool_dec (code h xs) (repeat true h)) as [full|no].
  - pose proof (proj1 (proj1 (signal h xs (strat_numeral (S (S (width h)))) ) full)) as a.
    rewrite strat_numeral_eval in a. lia.
  - rewrite (@closed h xs (VLParam (h+h)) (strat_numeral (S (S (width h)))) no) in hi. lia.
Qed.

Lemma low h : 0 < h -> val [] (base h) = 0.
Proof.
  intro pos.
  assert (zero : forall d, val [] (peak d) = 0).
  { intro d. induction d;[reflexivity|]. cbn [peak vlevel_eval].
    rewrite nth_overflow by (cbn;lia). lia. }
  pose proof (@outside_le h h (h+h) [] (le_n _)) as le. rewrite zero in le.
  assert (z : val [] (outside h h) = 0) by lia.
  destruct h as [|k];[lia|].
  unfold base,wrap,floor. cbn [gate vlevel_eval]. rewrite z,nth_overflow by (cbn;lia).
  reflexivity.
Qed.

Lemma rises h t : exists xs, val xs (base h) <= S (S (width h)) /\ t <= val xs (out h).
Proof.
  set (w := repeat false h ++ repeat true h).
  set (xs := SupportLadder.slots w 1 ++ [t]). exists xs.
  assert (len : length w = h+h) by (unfold w;now rewrite length_app,!repeat_length).
  destruct (SupportLadder.assignment w (le_n _) [t]) as [eq [le _]].
  fold xs in eq,le. rewrite len in eq,le.
  destruct (split_mask h h xs) as [r [lr [code0 quiet]]].
  rewrite eq in code0. unfold w in code0.
  assert (first : r = repeat false h).
  { apply (f_equal (firstn h)) in code0.
    rewrite !firstn_app,lr,repeat_length,!Nat.sub_diag in code0.
    rewrite (firstn_all2 r), (firstn_all2 (repeat false h)) in code0 by (rewrite ?lr,?repeat_length;lia).
    cbn in code0. now rewrite !app_nil_r in code0. }
  subst r. apply app_inv_head in code0. symmetry in code0.
  pose proof (proj1 (proj1 (signal h xs (VLParam (h+h))) code0)) as up.
  assert (last : val xs (VLParam (h+h)) = t).
  { unfold xs. cbn [vlevel_eval]. replace (h+h) with (length (SupportLadder.slots w 1)) at 1
      by now rewrite SupportLadder.width_slots. apply nth_middle. }
  split.
  - unfold base,wrap,floor. cbn [vlevel_eval]. rewrite (proj1 quiet eq_refl).
    pose proof (cap h xs (strat_numeral (S (S (width h))))) as m.
    rewrite strat_numeral_eval in m.
    pose proof (@peak_le h (h+h) xs ltac:(lia)). cbn [vlevel_imax_nat]. lia.
  - unfold out. cbn [vlevel_eval]. lia.
Qed.

Print Assumptions gap0.
Print Assumptions misses.
Print Assumptions low.
Print Assumptions rises.
