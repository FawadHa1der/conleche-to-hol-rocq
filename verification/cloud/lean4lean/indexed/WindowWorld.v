(** A public output on h+k+1 parameters. Enable the old pricing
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

Definition floor h k := gate h (strat_numeral (S (S (width h k)))).
Definition wrap h k u := VLMax (VLIMax u (outside h k)) (floor h k).
Definition base h k := wrap h k (reference (width h k)).
Definition change h k w i := wrap h k (edit (width h k) w i).
Definition out h k := VLMax (strat_numeral (S (width h k)))
  (VLMax (base h k) (gate h (VLParam (h+k)))).

Lemma gap0 h k w i xs : val xs (change h k w i) <= val xs (base h k).
Proof.
  pose proof (falls (width h k) w i xs).
  unfold base,change,wrap. cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (val xs (outside h k));lia.
Qed.

Lemma misses h k xs : ~ leap (base h k) (out h k) (S (width h k)) xs.
Proof.
  intros [lo hi]. unfold out in hi. cbn [vlevel_eval] in hi.
  rewrite strat_numeral_eval in hi. unfold base,wrap,floor in *. cbn [vlevel_eval] in *.
  destruct (list_eq_dec Bool.bool_dec (code h xs) (repeat true h)) as [full|no].
  - pose proof (proj1 (proj1 (signal h xs (strat_numeral (S (S (width h k)))) ) full)) as a.
    rewrite strat_numeral_eval in a. lia.
  - rewrite (@closed h xs (VLParam (h+k)) (strat_numeral (S (S (width h k)))) no) in hi. lia.
Qed.

Lemma low h k : 0 < h -> val [] (base h k) = 0.
Proof.
  intro pos.
  assert (zero : forall d, val [] (peak d) = 0).
  { intro d. induction d;[reflexivity|]. cbn [peak vlevel_eval].
    rewrite nth_overflow by (cbn;lia). lia. }
  pose proof (@outside_le h k (h+k) [] (le_n _)) as le. rewrite zero in le.
  assert (z : val [] (outside h k) = 0) by lia.
  destruct h as [|j];[lia|].
  unfold base,wrap,floor. cbn [gate vlevel_eval]. rewrite z,nth_overflow by (cbn;lia).
  reflexivity.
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
  split.
  - unfold base,wrap,floor. cbn [vlevel_eval]. rewrite (proj1 quiet eq_refl).
    pose proof (cap h xs (strat_numeral (S (S (width h k))))) as m.
    rewrite strat_numeral_eval in m.
    pose proof (@peak_le h (h+k) xs ltac:(lia)). cbn [vlevel_imax_nat]. lia.
  - unfold out. cbn [vlevel_eval]. lia.
Qed.

Print Assumptions gap0.
Print Assumptions misses.
Print Assumptions low.
Print Assumptions rises.
