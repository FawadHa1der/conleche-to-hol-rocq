(** Pure Nat.reprFast, including the 128-entry memo table and USize branch.
    The native USize.repr extern is separate; its pure source body is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanDecimalRender.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanDecimalFast.
Definition wordRepr width n := ScanDecimalRender.reprBytes(n mod width).
Definition reprArray width := map(wordRepr width)(seq 0 128).
Definition reprFast width n :=
  if n<?length(reprArray width)then nth n(reprArray width)[]else
  if n<?width then ScanDecimalRender.reprBytes n else ScanDecimalRender.reprBytes n.
Lemma array_length width : length(reprArray width)=128.
Proof. unfold reprArray;rewrite length_map,length_seq;reflexivity. Qed.
Lemma nth_sequence count n start d : n<count -> nth n(seq start count)d=start+n.
Proof.
  revert n start;induction count as[|count IH];intros n start Bound;[lia|].
  destruct n as[|n];cbn[seq nth];[lia|rewrite IH by lia;lia].
Qed.
Lemma array_read width n : n<128 -> nth n(reprArray width)[]=wordRepr width n.
Proof.
  intro Small;unfold reprArray.
  rewrite nth_indep with(d':=wordRepr width 0)by(rewrite length_map,length_seq;lia).
  rewrite map_nth,nth_sequence by assumption;reflexivity.
Qed.
Theorem refines width n : 128<=width -> reprFast width n=ScanDecimalRender.reprBytes n.
Proof.
  intro Width;unfold reprFast;rewrite array_length.
  destruct(n<?128)eqn:Small.
  - apply Nat.ltb_lt in Small;rewrite array_read by assumption.
    unfold wordRepr;rewrite Nat.mod_small by lia;reflexivity.
  - destruct(n<?width);reflexivity.
Qed.
Theorem word64_refines n : reprFast(2^64)n=ScanDecimalRender.reprBytes n.
Proof.
  apply refines;change(2^7<=2^64);apply Nat.pow_le_mono_r;lia.
Qed.
End ScanDecimalFast.
Print Assumptions ScanDecimalFast.word64_refines.
