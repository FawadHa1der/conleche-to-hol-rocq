(** Maximal points at the critical cut, one per support. The
    outside-zero probes include a signal of size b+1 so they also
    dominate clipped inputs for arbitrary output levels. *)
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

From Joint Require OutputCount.
From Joint Require Import OutputMark.

From Joint Require Import OutputRepair.
From Joint Require GuardSignal GuardCover.

Definition point_outer h k w :=
  SupportLadder.slots w (width h k-weight w) ++ [].

Definition point_inner h k w :=
  SupportLadder.slots w (width h k-weight w) ++ repeat 0 k ++ [S (S (width h k))].

Definition batch h k :=
  map (point_outer h k) (OutputCount.outer h k) ++
  map (point_inner h k) (OutputCount.inner h).

Lemma count h k : length (batch h k)=2*(2^h-1)*(2^k-1)+(2^h-2).
Proof.
  unfold batch. now rewrite length_app,!length_map,OutputCount.outer_size,OutputCount.inner_size.
Qed.

Lemma raise_slots d t xs : val xs (peak d)<=t ->
  forall i, i<d -> nth i xs 0<=nth i (SupportLadder.slots (code d xs) t) 0.
Proof.
  induction d as [|d ih];intros bound i lt;[lia|].
  cbn [peak vlevel_eval] in bound. cbn [code SupportLadder.slots].
  destruct (lt_dec i d).
  - rewrite app_nth1 by (rewrite SupportLadder.width_slots,code_length;lia). apply ih;lia.
  - rewrite app_nth2,SupportLadder.width_slots,code_length
      by (rewrite SupportLadder.width_slots,code_length;lia).
    replace i with d by lia. rewrite Nat.sub_diag. cbn [nth]. destruct (Nat.ltb_spec 0 (nth d xs 0));lia.
Qed.

Lemma radius d n xs : val xs (reference d)<=S n ->
  val xs (peak d)<=n-weight (code d xs).
Proof.
  intro low. destruct (Nat.eq_dec (val xs (peak d)) 0);[lia|].
  rewrite payment in low by lia. lia.
Qed.

Lemma shrink U v xs ys : vlevel_wf U v ->
  (forall i, i<U -> nth i xs 0<=nth i ys 0) -> val xs v<=val ys v.
Proof.
  intros wf le. transitivity (val (firstn U xs) v).
  - apply Nat.eq_le_incl. apply (@same_eval U);[|assumption].
    intros i lt. now rewrite GuardSignal.take,(proj2 (Nat.ltb_lt _ _) lt).
  - apply GuardLimit.monotone. intro i. rewrite GuardSignal.take.
    destruct (Nat.ltb_spec i U);[apply le;assumption|lia].
Qed.

Lemma inner_tail h k w i : length w=h -> h<=i -> i<width h k ->
  nth i (point_inner h k w) 0=if i=?h+k then S (S (width h k)) else 0.
Proof.
  intros len start stop. unfold point_inner.
  rewrite app_nth2,SupportLadder.width_slots,len by (rewrite SupportLadder.width_slots,len;lia).
  destruct (Nat.eqb_spec i (h+k)) as [->|ne].
  - rewrite app_nth2,repeat_length by (rewrite repeat_length;lia).
    replace (h+k-h-k) with 0 by lia. reflexivity.
  - unfold width in stop. rewrite app_nth1 by (rewrite repeat_length;lia).
    apply nth_repeat.
Qed.

Lemma quiet h k w : length w=h -> val (point_inner h k w) (outside h k)=0.
Proof.
  intro len. apply GuardSignal.outside_zero. intros i span.
  rewrite inner_tail by (unfold width;lia).
  destruct (Nat.eqb_spec i (h+k));lia.
Qed.

Lemma allowed_outer h k w : In w (OutputCount.outer h k) ->
  val (point_outer h k w) (base h k)<=S (width h k).
Proof.
  intro mem. destruct (@outer_slots h k w mem) as [active lt].
  apply OutputCount.outer_spec in mem as [len [miss live]].
  destruct (@sample _ w _ len active lt) as [_ [mask [paid _]]].
  fold (point_outer h k w) in mask,paid.
  set (xs:=point_outer h k w) in *.
  destruct (WindowGuard.masks h k xs) as [a b]. fold (width h k) in a,b.
  rewrite mask in a,b. rewrite a in miss.
  assert (on : val xs (outside h k)<>0) by tauto.
  pose proof (proj2 (signal h xs (strat_numeral (S (S (width h k))))) miss).
  pose proof (@MarkerRepair.cheaper h k xs on).
  pose proof (GuardDrop.covers h xs).
  pose proof (@outside_le h k (width h k) xs ltac:(unfold width;lia)).
  pose proof (GuardDrop.covers (width h k) xs).
  unfold base,WindowWorld.base,wrap,floor. cbn [vlevel_eval].
  unfold vlevel_imax_nat. destruct (val xs (outside h k));lia.
Qed.

Lemma allowed_inner h k w : In w (OutputCount.inner h) ->
  val (point_inner h k w) (base h k)<=S (width h k).
Proof.
  intro mem. apply OutputCount.inner_spec in mem as [len [miss active]].
  assert (lt : weight w<width h k)
    by (pose proof (proj1 (SupportWeight.sizes w));unfold width;lia).
  destruct (@SupportLadder.assignment w (width h k-weight w) ltac:(lia)
    (repeat 0 k ++ [S (S (width h k))])) as [mask [_ top]].
  fold (point_inner h k w) in mask,top. rewrite len in mask,top.
  specialize (top active). set (xs:=point_inner h k w) in *.
  pose proof (@quiet h k w len) as none. fold xs in none.
  pose proof (proj2 (signal h xs (strat_numeral (S (S (width h k))))) ltac:(now rewrite mask)).
  unfold base,WindowWorld.base,wrap,floor. cbn [vlevel_eval].
  rewrite none,(@payment h xs ltac:(lia)),mask. cbn [vlevel_imax_nat]. lia.
Qed.

Lemma inner_support h k xs : 2<=h ->
  code h xs<>repeat true h -> val xs (base h k)<=S (width h k) ->
  exists w, In w (OutputCount.inner h) /\
    forall i, i<h -> nth i xs 0<=nth i (point_inner h k w) 0.
Proof.
  intros many miss lo.
  destruct (list_eq_dec Bool.bool_dec (code h xs) (repeat false h)) as [none|some].
  - exists (true::repeat false (h-1)). split.
    + apply OutputCount.inner_spec. destruct h as [|[|h]];try lia.
      cbn [repeat length]. rewrite repeat_length. split;[lia|split;discriminate].
    + intros i lt.
      assert (quiet : forall j, j<h -> nth j xs 0=0).
      { clear many miss lo lt. induction h as [|h ih];intros j bound;[lia|].
        cbn [code repeat] in none. injection none as e f.
        destruct (Nat.eq_dec j h) as [->|ne];[apply Nat.ltb_ge in e;lia|apply ih;[assumption|lia]]. }
      rewrite quiet by assumption. lia.
  - exists (code h xs). split.
    + apply OutputCount.inner_spec. rewrite code_length. auto.
    + intros i lt. unfold point_inner. rewrite app_nth1 by
        (rewrite SupportLadder.width_slots,code_length;lia).
      apply raise_slots;[apply radius|assumption]. unfold base in lo. cbn [vlevel_eval] in lo. lia.
Qed.

Theorem cover h k v : 2<=h -> vlevel_wf (width h k) v ->
  (exists xs, leap (base h k) v (S (width h k)) xs) <->
  exists ys, In ys (batch h k) /\ S (width h k)<val ys v.
Proof.
  intros many wf. split.
  - intros [x cut]. pose proof (@leap_clip (base h k) v _ x cut) as clipped.
    set (xs:=map (clip (S (width h k))) x) in *.
    destruct clipped as [lo hi].
    assert (miss : code h xs<>repeat true h)
      by (intro full;pose proof (proj1 (@GuardLimit.open_at h k xs full));lia).
    destruct (Nat.eq_dec (val xs (outside h k)) 0) as [off|on].
    + destruct (@inner_support h k xs many miss lo) as [w [mem test]].
      exists (point_inner h k w). split.
      * unfold batch. apply in_app_iff. right. now apply in_map.
      * eapply Nat.lt_le_trans;[exact hi|]. apply (@shrink _ _ _ _ wf).
        intros i lt. destruct (lt_dec i h);[apply test;assumption|].
        rewrite inner_tail by (try exact (proj1 (proj1 (OutputCount.inner_spec h w) mem));lia).
        destruct (Nat.eqb_spec i (h+k)).
        -- unfold xs. rewrite map_zero by reflexivity. unfold clip. lia.
        -- pose proof (proj1 (GuardSignal.outside_zero _ _ _) off i ltac:(unfold width in lt;lia)). lia.
    + exists (point_outer h k (code (width h k) xs)). split.
      * unfold batch. apply in_app_iff. left. apply in_map.
        apply OutputCount.outer_spec. destruct (masks h k xs) as [a b].
        fold (width h k) in a,b. rewrite code_length,a. tauto.
      * eapply Nat.lt_le_trans;[exact hi|]. apply (@shrink _ _ _ _ wf).
        intros i lt. unfold point_outer. rewrite app_nil_r. apply raise_slots;[apply radius|assumption].
        unfold base,WindowWorld.base,wrap in lo. cbn [vlevel_eval] in lo.
        unfold vlevel_imax_nat in lo. destruct (val xs (outside h k));lia.
  - intros [ys [mem hi]]. exists ys. split;[|exact hi].
    unfold batch in mem. apply in_app_iff in mem as [m|m];apply in_map_iff in m as [w [<- valid]].
    + now apply allowed_outer.
    + now apply allowed_inner.
Qed.

Print Assumptions count.
Print Assumptions allowed_outer.
Print Assumptions allowed_inner.
Print Assumptions cover.
