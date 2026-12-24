(** An observation with sufficiently large coordinates rules out
    dependence on them, even at other values of the smaller coordinates
    and on all sub-supports. *)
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

Definition covered (z x:list nat) := forall i, nth i z 0=0 -> nth i x 0=0.

Lemma dormant u z x : covered z x -> val z u=0 -> val x u=0.
Proof.
  intros cover off. apply ZeroFace.zero in off as [zero dead].
  apply ZeroFace.zero. split;[assumption|]. intros i hit. apply cover,dead,hit.
Qed.

Theorem locality u z x y : covered z x -> covered z y ->
  (forall i, nth i z 0<=val z u -> nth i x 0=nth i y 0) ->
  val x u=val y u.
Proof.
  intros cx cy. induction u as [|u ih|a ih b jh|a ih b jh|i];cbn [vlevel_eval];intro eq.
  - reflexivity.
  - f_equal. apply ih. intros;apply eq;lia.
  - f_equal;[apply ih|apply jh];intros;apply eq;lia.
  - destruct (Nat.eq_dec (val z b) 0) as [zero|up].
    + rewrite (@dormant b z x cx zero),(@dormant b z y cy zero). reflexivity.
    + unfold vlevel_imax_nat in eq. destruct (val z b);[lia|].
      f_equal;[apply ih|apply jh];intros;apply eq;lia.
  - apply eq,le_n.
Qed.

Definition ray h k t := repeat 1 h ++ repeat 0 k ++ [t].

Lemma blocks h k t i : nth i (ray h k t) 0=
  if i <? h then 1 else if i =? h+k then t else 0.
Proof.
  unfold ray. destruct (Nat.ltb_spec i h) as [lt|ge].
  - rewrite app_nth1 by now rewrite repeat_length.
    assert (b : i<length (repeat 1 h)) by now rewrite repeat_length.
    now rewrite (nth_indep _ _ 1 b),nth_repeat.
  - rewrite app_nth2,repeat_length by (rewrite repeat_length;lia).
    destruct (Nat.eqb_spec i (h+k)) as [->|ne].
    + replace (h+k-h) with (length (repeat 0 k)) by (rewrite repeat_length;lia).
      apply nth_middle.
    + destruct (lt_dec (i-h) k) as [lt|large].
      * rewrite app_nth1 by now rewrite repeat_length. apply nth_repeat.
      * rewrite nth_overflow;[reflexivity|rewrite length_app,repeat_length;cbn;lia].
Qed.

Definition quiet h k (xs:list nat) :=
  forall i, h<=i -> i<>h+k -> nth i xs 0=0.

Lemma under_ray h k t xs : 0<t -> quiet h k xs -> covered (ray h k t) xs.
Proof.
  intros gt off i. rewrite blocks.
  destruct (Nat.ltb_spec i h),(Nat.eqb_spec i (h+k));intros;try lia. apply off;lia.
Qed.

Theorem silent h k u t : val (ray h k t) u<t ->
  forall x y, quiet h k x -> quiet h k y ->
  (forall i, i<h -> nth i x 0=nth i y 0) -> val x u=val y u.
Proof.
  intros low x y qx qy common.
  apply (@locality u (ray h k t) x y);[apply under_ray;auto;lia|apply under_ray;auto;lia|].
  intros i. rewrite blocks. destruct (Nat.ltb_spec i h) as [lt|ge];[auto|].
  destruct (Nat.eqb_spec i (h+k)) as [->|ne];[lia|].
  intros. now rewrite (qx i ge ne),(qy i ge ne).
Qed.

Theorem bounded h k u m : (forall t, val (ray h k t) u<=m) ->
  forall x y, quiet h k x -> quiet h k y ->
  (forall i, i<h -> nth i x 0=nth i y 0) -> val x u=val y u.
Proof. intros cap. apply (@silent h k u (S m)). specialize (cap (S m)). lia. Qed.

Lemma outside_zero h k xs : val xs (outside h k)=0 <->
  forall i, h<=i<h+k -> nth i xs 0=0.
Proof.
  induction k as [|k ih];[cbn [outside vlevel_eval];split;intros;lia|].
  cbn [outside vlevel_eval]. rewrite Nat.add_succ_r. split.
  - intros off i bound. destruct (Nat.eq_dec i (h+k)) as [->|ne];[lia|].
    apply (proj1 ih);lia.
  - intros off. assert (eq : val xs (outside h k)=0)
        by (apply ih;intros;apply off;lia).
    rewrite eq,off by lia. reflexivity.
Qed.

Lemma ray_cap h k t : val (ray h k t) (MarkerWorld.base h k)<=S (S (width h k)).
Proof.
  set (xs:=ray h k t).
  assert (off : val xs (outside h k)=0).
  { apply outside_zero. intros i span. unfold xs. rewrite blocks.
    destruct (Nat.ltb_spec i h),(Nat.eqb_spec i (h+k));lia. }
  assert (small : forall d, d<=h -> val xs (peak d)<=1).
  { induction d as [|d ih];intro le;[exact (Nat.le_0_l _)|].
    specialize (ih ltac:(lia)). cbn [peak vlevel_eval].
    assert (bit : nth d xs 0=1) by (unfold xs;rewrite blocks;destruct (Nat.ltb_spec d h);lia).
    lia. }
  pose proof (small h (le_n _)).
  pose proof (WindowGuard.cap h xs (strat_numeral (S (S (width h k))))) as floor_bound.
  rewrite strat_numeral_eval in floor_bound.
  assert (ref : val xs (reference h)<=S (S h)).
  { destruct (Nat.eq_dec (val xs (peak h)) 0) as [zero|gt].
    - unfold reference. cbn [vlevel_eval]. rewrite zero. apply Nat.le_0_l.
    - rewrite payment by lia.
      pose proof (proj1 (SupportWeight.sizes (code h xs))) as size.
      rewrite code_length in size. lia. }
  unfold MarkerWorld.base,WindowWorld.base,wrap,floor.
  cbn [vlevel_eval]. rewrite off. cbn [vlevel_imax_nat]. unfold width in *. lia.
Qed.

Lemma take d xs i : nth i (firstn d xs) 0=if i <? d then nth i xs 0 else 0.
Proof.
  revert xs i. induction d as [|d ih];intros [|x xs] [|i];try reflexivity.
  - destruct (S i <? S d);reflexivity.
  - exact (ih xs i).
Qed.

Theorem drop h k u xs :
  vlevel_wf (width h k) u ->
  (forall ys, val ys u<=val ys (MarkerWorld.base h k)) ->
  val xs (outside h k)=0 ->
  val xs u=val (firstn h xs) u.
Proof.
  intros wf le off.
  transitivity (val (firstn (width h k) xs) u).
  - apply (@SharedLevel.same_eval (width h k));[|assumption].
    intros i lt. now rewrite take,(proj2 (Nat.ltb_lt i _) lt).
  - apply (@bounded h k u (S (S (width h k)))).
    + intro t. exact (Nat.le_trans _ _ _ (le _) (ray_cap h k t)).
    + intros i hi ne. rewrite take. unfold width. destruct (Nat.ltb_spec i (S (h+k)));[|reflexivity].
      apply (proj1 (outside_zero _ _ _) off). lia.
    + intros i hi ne. rewrite take. destruct (Nat.ltb_spec i h);lia.
    + intros i lt. rewrite !take. unfold width. destruct (Nat.ltb_spec i (S (h+k))),(Nat.ltb_spec i h);lia.
Qed.

Print Assumptions dormant.
Print Assumptions locality.
Print Assumptions blocks.
Print Assumptions under_ray.
Print Assumptions silent.
Print Assumptions bounded.
Print Assumptions outside_zero.
Print Assumptions ray_cap.
Print Assumptions take.
Print Assumptions drop.
