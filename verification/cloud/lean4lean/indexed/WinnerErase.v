(** Suppress the extra unit on one support and one unique winner.
    The final imax restores the zero cut on the empty support. *)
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

Local Abbreviation price := SupportLadder.input.

Fixpoint masks d (ws:list word) :=
  match ws with
  | [] => price d
  | w::tail => VLMax (mark w (peak d)) (masks d tail)
  end.

Definition omit d w := masks d (remove (list_eq_dec Bool.bool_dec) w (words d)).
Definition reference d := VLIMax (VLSucc (price d)) (peak d).
Definition edit d w i := VLIMax
  (VLMax (omit d w) (VLSucc (bump d (other d i)))) (peak d).

Lemma masks_wf d ws : incl ws (words d) -> vlevel_wf (S d) (masks d ws).
Proof.
  pose proof (proj1 (SupportLadder.wf d)) as f.
  induction ws as [|w ws ih];intro sub;[exact f|].
  split;[|apply ih;intros x m;apply sub;now right].
  pose proof (proj1 (lengths d w) (sub w (or_introl eq_refl))) as len.
  apply marked;[lia|]. exact (proj1 (@formed (S d) d VLZero ltac:(lia) I)).
Qed.

Lemma valid_pair d w i : vlevel_wf (S d) (reference d) /\ vlevel_wf (S d) (edit d w i).
Proof.
  pose proof (proj1 (@formed (S d) d VLZero ltac:(lia) I)) as p.
  pose proof (proj1 (SupportLadder.wf d)) as a.
  pose proof (proj1 (proj2 (@formed (S d) d _ ltac:(lia)
    (@WinnerPeak.scoped d i (S d) ltac:(lia))))) as b.
  unfold reference,edit. split;[exact (conj a p)|]. split;[split;[|exact b]|exact p].
  apply masks_wf. intros x m. apply in_remove in m. tauto.
Qed.

Lemma lookup d ws xs : incl ws (words d) ->
  let x := val xs (price d) in let y := val xs (masks d ws) in
  x <= y <= S x /\ (x < y <-> In (code d xs) ws).
Proof.
  induction ws as [|w ws ih];intro sub;[cbn [masks In];intuition lia|].
  specialize (ih ltac:(intros x hit;apply sub;now right)).
  pose proof (proj1 (lengths d w) (sub w (or_introl eq_refl))) as len.
  pose proof (@locate w xs (peak d) ltac:(rewrite len;lia)) as h.
  rewrite len in h. cbn [masks vlevel_eval In]. unfold SupportLadder.input in *.
  split;[lia|]. rewrite <- (proj2 ih). destruct h as [le test].
  assert (eq : w = code d xs <-> code d xs = w) by (split;auto). rewrite eq,<-test. lia.
Qed.

Lemma missing d w xs :
  val xs (omit d w) =
   if list_eq_dec Bool.bool_dec (code d xs) w then val xs (price d)
   else S (val xs (price d)).
Proof.
  unfold omit. destruct (@lookup d (remove (list_eq_dec Bool.bool_dec) w (words d)) xs
    ltac:(intros z m;apply in_remove in m;tauto)) as [le hit].
  destruct (list_eq_dec Bool.bool_dec (code d xs) w) as [e|ne].
  - apply Nat.le_antisymm;[apply Nat.nlt_ge;rewrite hit,e;apply remove_In|exact (proj1 le)].
  - assert (inlist : In (code d xs) (remove (list_eq_dec Bool.bool_dec) w (words d))).
    { apply in_in_remove;[congruence|]. apply lengths,code_length. }
    apply hit in inlist. lia.
Qed.

Theorem changed_iff d w i xs :
  val xs (edit d w i) <> val xs (reference d) <->
  code d xs = w /\ val xs (other d i) < val xs (peak d).
Proof.
  pose proof (@monotone d xs (other d i) (proj1 (bounds d i xs))) as le.
  pose proof (maximal d xs i) as hit.
  assert (p : val xs (peak d) <= val xs (price d)) by (rewrite SupportLadder.price;lia).
  unfold edit,reference. cbn [vlevel_eval]. rewrite missing. unfold vlevel_imax_nat.
  destruct (list_eq_dec Bool.bool_dec (code d xs) w), (val xs (peak d));intuition lia.
Qed.

Lemma falls d w i xs : val xs (edit d w i) <= val xs (reference d).
Proof.
  pose proof (@monotone d xs (other d i) (proj1 (bounds d i xs))) as le.
  unfold edit,reference. cbn [vlevel_eval]. rewrite missing. unfold vlevel_imax_nat.
  destruct (list_eq_dec Bool.bool_dec (code d xs) w), (val xs (peak d));lia.
Qed.

Print Assumptions masks_wf.
Print Assumptions valid_pair.
Print Assumptions lookup.
Print Assumptions missing.
Print Assumptions changed_iff.
Print Assumptions falls.
