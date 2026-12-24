(** Set each positive coordinate to U minus support size. The
    ordinary price lands exactly on the critical cut b=U+1. *)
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

Lemma outer_slots h k w : In w (OutputCount.outer h k) ->
  w<>repeat false (width h k) /\ weight w<width h k.
Proof.
  intro ok. apply OutputCount.outer_spec in ok as [len [miss live]].
  destruct (SupportWeight.sizes w) as [le [_ full]].
  split.
  - intro eq. apply live. rewrite eq. cbn [width repeat List.tl].
    rewrite Nat.add_comm,repeat_app,firstn_app,repeat_length,Nat.sub_diag,firstn_all2
      by (rewrite repeat_length;lia). now rewrite firstn_O,app_nil_r.
  - assert (w<>repeat true (length w)).
    { rewrite len. intro e. apply miss. rewrite e.
      replace (width h k) with (S k+h) by (unfold width;lia).
      rewrite repeat_app,skipn_app,repeat_length,Nat.sub_diag,skipn_all2 by (rewrite repeat_length;lia).
      reflexivity. }
    destruct (Nat.eq_dec (weight w) (length w));[contradiction (H (full e))|lia].
Qed.

Lemma repair_outer h k w : In w (OutputCount.outer h k) ->
  exists xs, leap (base h k) (outer_bonus h k w) (S (width h k)) xs.
Proof.
  intro ok. destruct (@outer_slots h k w ok) as [active lt].
  apply OutputCount.outer_spec in ok as [len [miss live]].
  destruct (@sample _ w _ len active lt) as [_ [mask [paid marked]]].
  set (xs:=SupportLadder.slots w (width h k-weight w)++[]) in *.
  destruct (WindowGuard.masks h k xs) as [a b]. fold (width h k) in a,b.
  rewrite mask in a,b. rewrite a in miss.
  assert (on : val xs (outside h k)<>0) by tauto.
  pose proof (proj2 (signal h xs (strat_numeral (S (S (width h k))))) miss).
  pose proof (@MarkerRepair.cheaper h k xs on).
  pose proof (GuardDrop.covers h xs).
  pose proof (@outside_le h k (width h k) xs ltac:(unfold width;lia)).
  pose proof (GuardDrop.covers (width h k) xs).
  exists xs. unfold leap,base,WindowWorld.base,wrap,floor,outer_bonus.
  cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (val xs (outside h k));split;lia.
Qed.

Lemma repair_inner h k w : In w (OutputCount.inner h) ->
  exists xs, leap (base h k) (inner_bonus h w) (S (width h k)) xs.
Proof.
  intro ok. apply OutputCount.inner_spec in ok as [len [miss active]].
  assert (lt : weight w<width h k)
    by (pose proof (proj1 (SupportWeight.sizes w));unfold width;lia).
  destruct (@sample _ w _ len active lt) as [size [mask [paid marked]]].
  set (xs:=SupportLadder.slots w (width h k-weight w)++[]) in *.
  pose proof (@MarkerRepair.bare h k xs ltac:(lia) ltac:(now rewrite mask)).
  pose proof (GuardDrop.covers h xs).
  exists xs. unfold leap,base,inner_bonus. cbn [vlevel_eval]. split;lia.
Qed.

Print Assumptions outer_slots.
Print Assumptions repair_outer.
Print Assumptions repair_inner.
