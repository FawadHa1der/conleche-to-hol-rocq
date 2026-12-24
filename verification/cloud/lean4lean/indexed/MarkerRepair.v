(** On a live outside slot, the price of all coordinates strictly
    dominates that of the markers, allowing one unit of slack.
    On the complementary face a marker edit can pay for the missing cut. *)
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

From Joint Require Import WindowExact WindowExactCount MarkerWorld.

Lemma heavier h k xs : val xs (outside h k) <> 0 ->
  weight (code h xs) < weight (code (width h k) xs).
Proof.
  intro live. destruct (split_mask h k xs) as [r [len [eq off]]].
  assert (extra : 0 < weight r).
  { destruct (Nat.eq_dec (weight r) 0) as [zero|nz];[|lia].
    apply (proj1 (proj2 (SupportWeight.sizes r))) in zero.
    rewrite len in zero. contradiction (live (proj1 off zero)). }
  cbn [width code weight]. rewrite eq,weight_app.
  destruct (0 <? nth (h+k) xs 0);lia.
Qed.

Lemma cheaper h k xs : val xs (outside h k) <> 0 ->
  val xs (reference h) < val xs (reference (width h k)).
Proof.
  intro live. pose proof (@heavier h k xs live).
  pose proof (@outside_le h k (width h k) xs ltac:(unfold width;lia)).
  pose proof (@peak_le h (width h k) xs ltac:(unfold width;lia)).
  rewrite (@payment (width h k) xs ltac:(lia)).
  destruct (Nat.eq_dec (val xs (peak h)) 0) as [zero|pos].
  - unfold reference. cbn [vlevel_eval]. rewrite zero. cbn [vlevel_imax_nat]. lia.
  - rewrite payment by lia. lia.
Qed.

Lemma one_unit d w i xs :
  val xs (reference d) <= S (val xs (edit d w i)).
Proof.
  unfold edit,reference. cbn [vlevel_eval]. rewrite missing.
  unfold vlevel_imax_nat. destruct (list_eq_dec Bool.bool_dec (code d xs) w),
    (val xs (peak d));lia.
Qed.

Lemma live_price h k w i xs : val xs (outside h k) <> 0 ->
  val xs (reference h) <= val xs (change h k w i).
Proof.
  intro live. pose proof (@cheaper h k xs live).
  pose proof (one_unit (width h k) w i xs).
  unfold change,wrap. cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (val xs (outside h k));lia.
Qed.

Lemma quiet h k w i xs : val xs (outside h k) = 0 ->
  val xs (change h k w i) = val xs (WindowWorld.base h k).
Proof.
  intro zero. unfold change,WindowWorld.base,wrap. cbn [vlevel_eval].
  now rewrite zero.
Qed.

Lemma separate h k w i v j xs :
  val xs (outer h k w i) <> val xs (MarkerWorld.base h k) ->
  val xs (inner h k v j) <> val xs (MarkerWorld.base h k) -> False.
Proof.
  intros outer_hit inner_hit. unfold outer,inner,MarkerWorld.base in *.
  cbn [vlevel_eval] in *.
  destruct (Nat.eq_dec (val xs (outside h k)) 0) as [zero|live].
  - apply outer_hit. now rewrite (@quiet h k w i xs zero).
  - pose proof (@live_price h k w i xs live).
    pose proof (WindowWorld.gap0 h k w i xs).
    pose proof (WinnerErase.falls h v j xs). lia.
Qed.

Lemma repair_outer h k w i : In (w,i) (WindowExactCount.labels h k) ->
  exists xs, leap (outer h k w i) (MarkerWorld.out h k) (S (width h k)) xs.
Proof.
  intro mem. apply WindowExactCount.listed in mem as [len [win hit]].
  destruct (@WindowLower.repair h k w i len win hit) as [xs [lo hi]].
  assert (live : val xs (outside h k) <> 0).
  { intro off. rewrite (@quiet h k w i xs off) in lo.
    exact (@WindowWorld.misses h k xs (conj lo hi)). }
  pose proof (@live_price h k w i xs live). exists xs.
  unfold leap,outer,MarkerWorld.out. cbn [vlevel_eval]. split;lia.
Qed.

Lemma short h k xs : length xs <= h -> val xs (outside h k) = 0.
Proof.
  intro len. induction k as [|k ih];[reflexivity|].
  cbn [outside vlevel_eval]. now rewrite ih,nth_overflow by lia.
Qed.

Lemma bare h k xs : length xs <= h -> code h xs <> repeat true h ->
  val xs (WindowWorld.base h k) <= val xs (peak h).
Proof.
  intros len absent.
  pose proof (proj2 (SupportWeight.signal h xs
    (strat_numeral (S (S (width h k))))) absent) as cap.
  unfold WindowWorld.base,wrap,floor. cbn [vlevel_eval].
  rewrite (@short h k xs len). cbn [vlevel_imax_nat]. lia.
Qed.

Lemma repair_inner h k w i : In (w,i) (WinnerLower.active h) ->
  exists xs, leap (inner h k w i) (MarkerWorld.out h k) (S (width h k)) xs.
Proof.
  intro mem. apply WinnerLower.label in mem as [len [absent hit]].
  set (t := S (width h k) - weight w).
  pose proof (proj1 (SupportWeight.sizes w)) as le.
  assert (big : 1 < t) by (unfold t,width;lia).
  set (xs := focus w i t ++ []). exists xs.
  destruct (WinnerFocus.program w i big []) as [mask [low [_ top]]].
  specialize (top hit). fold xs in mask,low,top. rewrite len in mask,low,top.
  assert (paid : val xs (reference h) = S (S (width h k))).
  { rewrite payment by lia. rewrite mask,top. unfold t,width. lia. }
  assert (discount : val xs (edit h w i) <> val xs (reference h)).
  { apply changed_iff. split;[exact mask|lia]. }
  pose proof (WinnerErase.falls h w i xs).
  assert (size : length xs <= h).
  { unfold xs. rewrite length_app,WinnerFocus.width,len. cbn. lia. }
  pose proof (@bare h k xs size ltac:(now rewrite mask)).
  unfold leap,inner,MarkerWorld.out. cbn [vlevel_eval].
  unfold t in *. split;lia.
Qed.

Print Assumptions heavier.
Print Assumptions cheaper.
Print Assumptions one_unit.
Print Assumptions live_price.
Print Assumptions quiet.
Print Assumptions separate.
Print Assumptions repair_outer.
Print Assumptions short.
Print Assumptions bare.
Print Assumptions repair_inner.
