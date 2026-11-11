(** Exact range bookkeeping when the descending sweep marks a deferred
    entry. Existing handled locations remain covered and the new slot joins. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaSlots AguaLArenaProbe AguaLArenaGrowMarks AguaLArenaRehashRangesInvariant.
Import X64Words AguaLArenaSlots AguaLArenaProbe AguaLArenaGrowMarks AguaLArenaRehashRangesInvariant.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSweepMarkRanges.
Definition InMarks ranges j := (U (rangeA0 ranges)<=U j /\ U j<U (rangeA1 ranges)) \/ InSecond ranges j.
Local Opaque U W add mul.
Theorem add_mark_preserves n i ranges j : U i<=U j -> InMarks ranges j -> InMarks (addMark n i ranges) j.
Proof.
  intros Lower Location; unfold addMark,InMarks,InSecond in *.
  destruct (U (mul i (W 2))<?U n); cbn [rangeA0 rangeA1 rangeB0 rangeB1].
  - destruct (eqb (rangeA1 ranges) (W 0)) eqn:Empty.
    + apply eqb_spec in Empty; destruct Location as [[Lo Hi]|Other]; [rewrite Empty,zero_unsigned in Hi; pose proof (U_range j); lia|right; exact Other].
    + destruct Location as [[Lo Hi]|Other]; [left; split; assumption|right; exact Other].
  - destruct (eqb (rangeB1 ranges) (W 0)) eqn:Empty.
    + apply eqb_spec in Empty; destruct Location as [Other|[Lo Hi]]; [left; exact Other|rewrite Empty,zero_unsigned in Hi; pose proof (U_range j); lia].
    + destruct Location as [Other|[Lo Hi]]; [left; exact Other|right; split; assumption].
Qed.
Theorem add_mark_contains n i ranges : U i<U n ->
  (rangeA1 ranges=W 0 \/ U i<U (rangeA1 ranges)) ->
  (rangeB1 ranges=W 0 \/ U i<U (rangeB1 ranges)) -> InMarks (addMark n i ranges) i.
Proof.
  intros I A B; unfold addMark,InMarks,InSecond; destruct (U (mul i (W 2))<?U n);
    cbn [rangeA0 rangeA1 rangeB0 rangeB1].
  - left; split; [reflexivity|]; destruct (eqb (rangeA1 ranges) (W 0)) eqn:Empty.
    + rewrite (probe_counter_next n i I); lia.
    + apply eqb_false in Empty; destruct A; [contradiction|assumption].
  - right; split; [reflexivity|]; destruct (eqb (rangeB1 ranges) (W 0)) eqn:Empty.
    + rewrite (probe_counter_next n i I); lia.
    + apply eqb_false in Empty; destruct B; [contradiction|assumption].
Qed.
Theorem add_mark_ends n i ranges : U i<U n ->
  (rangeA1 ranges=W 0 \/ U i<U (rangeA1 ranges)) -> U (rangeA1 ranges)<=U n ->
  (rangeB1 ranges=W 0 \/ U i<U (rangeB1 ranges)) -> U (rangeB1 ranges)<=U n ->
  (rangeA1 (addMark n i ranges)=W 0 \/ U i<U (rangeA1 (addMark n i ranges))) /\
  U (rangeA1 (addMark n i ranges))<=U n /\
  (rangeB1 (addMark n i ranges)=W 0 \/ U i<U (rangeB1 (addMark n i ranges))) /\
  U (rangeB1 (addMark n i ranges))<=U n.
Proof.
  intros I A AB B BB; unfold addMark; destruct (U (mul i (W 2))<?U n);
    cbn [rangeA0 rangeA1 rangeB0 rangeB1].
  - destruct (eqb (rangeA1 ranges) (W 0)); [|exact (conj A (conj AB (conj B BB)))].
    split; [right; rewrite (probe_counter_next n i I); lia|]; split;
      [rewrite (probe_counter_next n i I); lia|exact (conj B BB)].
  - destruct (eqb (rangeB1 ranges) (W 0)); [|exact (conj A (conj AB (conj B BB)))].
    split; [exact A|]; split; [exact AB|]; split;
      [right; rewrite (probe_counter_next n i I); lia|rewrite (probe_counter_next n i I); lia].
Qed.
Print Assumptions add_mark_contains.
End AguaLArenaSweepMarkRanges.
