(** A new repair at full marker support. Remove only the floor
    in the hidden input. The public output still includes it. *)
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
From Joint Require GuardLimit.

Definition drop h k :=
  VLMax (VLIMax (reference (width h k)) (outside h k)) (reference h).

Lemma scoped h k : vlevel_wf (width h k) (drop h k).
Proof.
  destruct (MarkerWorld.formed_all h k [] 0) as [[[a _] b] _]. now split.
Qed.

Lemma below h k xs : val xs (drop h k) <= val xs (base h k).
Proof.
  unfold drop,base,WindowWorld.base,wrap. cbn [vlevel_eval]. lia.
Qed.

Lemma covers d xs : val xs (peak d) <= val xs (reference d).
Proof.
  destruct (Nat.eq_dec (val xs (peak d)) 0);[lia|].
  rewrite payment by lia. lia.
Qed.

Lemma full h k xs : val xs (drop h k) <> val xs (base h k) ->
  code h xs=repeat true h.
Proof.
  intro diff. destruct (list_eq_dec Bool.bool_dec (code h xs) (repeat true h)) as [eq|ne];[assumption|].
  exfalso. apply diff. unfold drop,base,WindowWorld.base,wrap,floor. cbn [vlevel_eval].
  pose proof (proj2 (SupportWeight.signal h xs (strat_numeral (S (S (width h k))))) ne).
  pose proof (covers h xs). lia.
Qed.

Lemma repair h k : leap (drop h k) (out h k) (S (width h k)) (GuardLimit.point h).
Proof.
  split;[|apply GuardLimit.high].
  pose (xs:=GuardLimit.point h).
  destruct (@SupportLadder.assignment (repeat true h) 1 (le_n _) []) as [mask [hi _]].
  rewrite app_nil_r,repeat_length in mask,hi. fold (GuardLimit.point h) in mask,hi. fold xs in mask,hi |- *.
  assert (small : val xs (reference h)<=S (S h)).
  { unfold reference. cbn [vlevel_eval]. rewrite SupportLadder.price,mask,SupportLadder.full.
    unfold vlevel_imax_nat. destruct (val xs (peak h));lia. }
  assert (quiet : val xs (outside h k)=0).
  { apply MarkerRepair.short. unfold xs. now rewrite GuardLimit.point_eq,repeat_length. }
  unfold drop. cbn [vlevel_eval]. rewrite quiet. cbn [vlevel_imax_nat]. unfold width in *. lia.
Qed.

Lemma missing h k t xs : In t (tickets h k) -> sees h k t xs -> code h xs<>repeat true h.
Proof.
  destruct t as [[] [w i]];intro hit;apply MarkerCount.listed in hit;intro diff.
  - apply WindowExactCount.listed in hit as [_ [[miss _] _]].
    apply exterior in diff as [<- _]. destruct (masks h k xs) as [cut _].
    fold (width h k) in cut. now rewrite <-cut.
  - apply WinnerLower.label in hit as [_ [miss _]].
    now apply interior in diff as [<- _].
Qed.

Print Assumptions scoped.
Print Assumptions below.
Print Assumptions covers.
Print Assumptions full.
Print Assumptions repair.
Print Assumptions missing.
