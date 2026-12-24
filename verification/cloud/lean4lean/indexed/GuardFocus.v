(** Every price strictly above the cut contains a canonical focused
    witness, even if several coordinates tie for the maximum. *)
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

Definition probe b w i := focus w i (b-weight w) ++ [].

Lemma attain d xs x : 0<x -> x<=val xs (peak d) ->
  exists i, In i (positions (code d xs)) /\ x<=nth i xs 0.
Proof.
  intros pos. induction d as [|d ih];cbn [peak vlevel_eval];intro le;[lia|].
  cbn [code positions]. destruct (Nat.leb_spec x (nth d xs 0)) as [yes|no].
  - exists d. rewrite (proj2 (Nat.ltb_lt 0 (nth d xs 0)) ltac:(lia)). cbn [In]. rewrite code_length. auto.
  - destruct (ih ltac:(lia)) as [i [hit big]].
    exists i. destruct (0 <? nth d xs 0);cbn [In];auto.
Qed.

Lemma trim d xs i x : x<=nth i xs 0 ->
  forall j, nth j (focus (code d xs) i x) 0<=nth j xs 0.
Proof.
  intros big. induction d as [|d ih];intros j;[destruct j;cbn;lia|].
  cbn [code focus]. rewrite code_length.
  destruct (lt_dec j d).
  - rewrite app_nth1 by (rewrite WinnerFocus.width,code_length;lia). apply ih.
  - rewrite app_nth2 by (rewrite WinnerFocus.width,code_length;lia).
    rewrite WinnerFocus.width,code_length.
    destruct (Nat.eq_dec j d) as [->|ne].
    + rewrite Nat.sub_diag. cbn [nth].
      destruct (Nat.ltb_spec 0 (nth d xs 0)),(Nat.eqb_spec d i);subst;lia.
    + destruct (j-d) as [|[|m]] eqn:e;[lia|cbn;lia|cbn;lia].
Qed.

Theorem reduce d b xs : d<b -> code d xs<>repeat true d ->
  b<val xs (reference d) ->
  exists i, In i (positions (code d xs)) /\
    let ys:=probe b (code d xs) i in
    code d ys=code d xs /\ val ys (reference d)=S b /\
    forall j, nth j ys 0<=nth j xs 0.
Proof.
  intros small miss high.
  assert (pos : 0<val xs (peak d)).
  { destruct (Nat.eq_dec (val xs (peak d)) 0) as [zero|];[|lia].
    unfold reference in high. cbn [vlevel_eval] in high. rewrite zero in high. cbn [vlevel_imax_nat] in high. lia. }
  rewrite payment in high by exact pos.
  destruct (SupportWeight.sizes (code d xs)) as [le [_ all]].
  rewrite code_length in le,all.
  assert (big : 1<b-weight (code d xs)) by (assert (weight (code d xs)<>d) by auto;lia).
  destruct (@attain d xs (b-weight (code d xs)) ltac:(lia) ltac:(lia)) as [i [hit raised]].
  exists i. split;[exact hit|]. cbv zeta. unfold probe.
  destruct (WinnerFocus.program (code d xs) i big []) as [mask [_ [_ top]]]. specialize (top hit).
  rewrite code_length in mask,top. split;[exact mask|]. split.
  - rewrite payment by lia. rewrite mask,top. lia.
  - rewrite app_nil_r. apply trim,raised.
Qed.

Print Assumptions attain.
Print Assumptions trim.
Print Assumptions reduce.
