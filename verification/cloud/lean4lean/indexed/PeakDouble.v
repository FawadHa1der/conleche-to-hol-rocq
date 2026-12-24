(** Simultaneous support-specific winner edits. Delete both support
    masks, then restore each only when its designated coordinate is
    not the unique peak. The two indices may coincide. *)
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

Local Abbreviation price := SupportLadder.input.
Local Abbreviation eqw := (list_eq_dec Bool.bool_dec).

Definition remainder d w v := remove eqw w (remove eqw v (words d)).

Definition double d w i v j :=
  VLIMax
    (VLMax (masks d (remainder d w v))
       (VLMax (mark w (other d i)) (mark v (other d j))))
    (peak d).

Lemma subset d w v : incl (remainder d w v) (words d).
Proof.
  intros z mem. unfold remainder in mem.
  apply in_remove in mem as [mem _]. apply in_remove in mem. tauto.
Qed.

Lemma masks_scoped d ws : incl ws (words d) -> vlevel_wf d (masks d ws).
Proof.
  pose proof (proj1 (@formed d d VLZero (le_n _) I)) as p.
  induction ws as [|w ws ih];intro sub.
  - exact (proj1 (proj2 (@formed d d (peak d) (le_n _) p))).
  - split.
    + apply marked;[|exact p]. apply Nat.eq_le_incl,lengths,sub. now left.
    + apply ih. intros z hit. apply sub. now right.
Qed.

Theorem scoped d w i v j : length w=d -> length v=d ->
  vlevel_wf d (double d w i v j).
Proof.
  intros a b. split;[|exact (proj1 (@formed d d VLZero (le_n _) I))].
  split;[apply masks_scoped,subset|].
  split;apply marked;try lia;apply WinnerPeak.scoped,le_n.
Qed.

(** This bound on the guard works even if the initial level is
    strictly smaller than some of the selected coordinates. *)
Lemma guard_bound w xs z :
  val xs (mark w z)<=S (val xs (bump (length w) z)).
Proof.
  induction w as [|[|] w ih];cbn [length mark bump vlevel_eval];[lia| |lia].
  unfold vlevel_imax_nat. destruct (nth (length w) xs 0);lia.
Qed.

Lemma guard d w i xs : length w=d ->
  let x := val xs (price d) in
  let m := val xs (mark w (other d i)) in
  m<=S x /\
  (code d xs=w -> Nat.max x m=Nat.max x (S (val xs (bump d (other d i))))) /\
  (code d xs<>w -> m<=x).
Proof.
  intros len x m. pose proof (guard_bound w xs (other d i)) as le.
  rewrite len in le. fold m in le.
  destruct (lt_dec (val xs (other d i)) (val xs (peak d))) as [strict|large].
  - apply strictly in strict. fold x in strict. split;[lia|]. split;intro;lia.
  - pose proof (@locate w xs (other d i) ltac:(rewrite len;lia)) as hit.
    rewrite len in hit. pose proof (proj1 (bounds d i xs)).
    assert (paid : val xs (bump d (other d i))=x).
    { unfold x. rewrite grows,SupportLadder.price by lia. lia. }
    rewrite paid in hit |- *. fold m in hit.
    destruct hit as [cap [found rise]]. split;[exact cap|]. split.
    + intro eq. specialize (rise eq). lia.
    + intro ne. apply Nat.nlt_ge. now intro big;apply ne,found.
Qed.

Lemma price_two d w v xs : val xs (masks d (remainder d w v))=
  if eqw (code d xs) w then val xs (price d)
  else if eqw (code d xs) v then val xs (price d) else S (val xs (price d)).
Proof.
  destruct (@WinnerErase.lookup d (remainder d w v) xs (@subset d w v)) as [le hit].
  destruct (eqw (code d xs) w) as [a|a].
  - apply Nat.le_antisymm;[apply Nat.nlt_ge;rewrite hit,a;apply remove_In|lia].
  - destruct (eqw (code d xs) v) as [b|b].
    + apply Nat.le_antisymm;[apply Nat.nlt_ge|lia].
      rewrite hit,b. unfold remainder. intro mem. apply in_remove in mem as [mem _].
      exact (remove_In eqw _ _ mem).
    + assert (inside : In (code d xs) (remainder d w v)).
      { unfold remainder. apply in_in_remove;[congruence|]. apply in_in_remove;[congruence|].
        apply lengths,code_length. }
      apply hit in inside. lia.
Qed.

Theorem eval d w i v j xs : length w=d -> length v=d -> w<>v ->
  val xs (double d w i v j)=
    if eqw (code d xs) w then val xs (edit d w i) else val xs (edit d v j).
Proof.
  intros len size apart.
  destruct (@guard d w i xs len) as [cap [on off]].
  destruct (@guard d v j xs size) as [cap' [on' off']].
  unfold double,edit. cbn [vlevel_eval]. rewrite price_two,!missing.
  destruct (eqw (code d xs) w) as [a|a].
  - specialize (on a). specialize (off' ltac:(congruence)). f_equal. lia.
  - destruct (eqw (code d xs) v) as [b|b].
    + specialize (on' b). specialize (off a). f_equal. lia.
    + pose proof (@monotone d xs (other d j) (proj1 (bounds d j xs))).
      f_equal. lia.
Qed.

Print Assumptions scoped.
Print Assumptions guard_bound.
Print Assumptions guard.
Print Assumptions price_two.
Print Assumptions eval.
