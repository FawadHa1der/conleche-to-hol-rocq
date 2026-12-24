(** Reserve the first winner on the full marker-only support.
    Its two probes have the same support as the all-marker unit
    point and increase just that one coordinate. *)
From Stdlib Require Import List Arith Lia Bool.
From Joint Require Import WinnerFocus WindowCount MarkerCount.
From Joint Require WinnerLower GuardFocus GuardLimit PeakCount PeakBatch SupportLadder.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition last h k := GuardFocus.probe (S (width h k)) (repeat true h) 0.
Definition final h : tag := (false,(repeat true h,0)).

Lemma listed h k : 0<h ->
  In (final h) (PeakCount.tickets h k) /\ ~In (final h) (MarkerCount.tickets h k).
Proof.
  intro pos. unfold final. rewrite PeakCount.member,MarkerCount.listed,WinnerLower.label.
  split.
  - split;[apply repeat_length|].
    destruct h as [|h];[lia|]. clear pos. induction h;[now left|now right].
  - intros [_ [bad _]]. now apply bad.
Qed.

Lemma first h b : focus (repeat true (S h)) 0 b=b::repeat 1 h.
Proof.
  induction h as [|h ih];[reflexivity|].
  change (focus (repeat true (S h)) 0 b ++ [if length (repeat true (S h))=?0 then b else 1]
    = b::repeat 1 (S h)).
  rewrite ih,repeat_length. change ((b::repeat 1 h) ++ [1] = b::repeat 1 (S h)).
  replace (S h) with (h+1) by lia. now rewrite repeat_app.
Qed.

Theorem interp h k : 0<h -> forall i,
  let a:=nth i (GuardLimit.point h) 0 in
  let x:=nth i (last h k) 0 in
  let y:=nth i (PeakBatch.ask h k (final h)) 0 in
  a<=x /\ x<=y /\ (a=0 -> y=0) /\ (a<x -> x<y).
Proof.
  intros pos i. destruct h as [|h];[lia|]. cbv zeta.
  unfold last,PeakBatch.ask,final,GuardFocus.probe. cbn [fst snd].
  rewrite GuardLimit.point_eq,!app_nil_r,!first,SupportLadder.full.
  destruct i;cbn [nth repeat];unfold width;lia.
Qed.

Print Assumptions listed.
Print Assumptions first.
Print Assumptions interp.
