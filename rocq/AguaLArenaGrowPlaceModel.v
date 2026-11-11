(** Independent physical ktopQW model: move to a free slot, keep in place,
    or mark the old slot and extend its deferred range. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowMarks AguaLArenaGrowPlaceCode.
Import X64Words AguaL AguaLArenaGrowMarks AguaLArenaGrowPlaceCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowPlaceModel.
Definition placement a n ob bt i j x v q ranges m :=
  if U x<=?U bt then
    (set64 (set64 (set64 m a (add ob (mul j (W 2))) v) a (add (add ob (mul j (W 2))) (W 1)) q)
      a (add ob (mul i (W 2))) (W 0),ranges)
  else if eqb j i then (m,ranges)
  else (set64 m a (add ob (mul i (W 2))) (add v (W 9223372036854775808)),addMark n i ranges).
Local Opaque U W add mul.
Theorem top_place_model sa s :
  (heap (topPlaceState sa s),rangesOf (topPlaceState sa s))=
  placement (tierA sa (locals s 0)) (locals s 2) (locals s 5) (locals s 14) (locals s 3)
    (locals s 12) (locals s 7) (locals s 9) (locals s 10) (rangesOf s) (heap s).
Proof.
  unfold topPlaceState,placement; destruct (U (locals s 7)<=?U (locals s 14)); [reflexivity|].
  destruct (eqb (locals s 12) (locals s 3)); [reflexivity|].
  rewrite mark_range_heap,mark_range_model; reflexivity.
Qed.
Theorem top_place_other sa s j : j<>18%nat -> j<>19%nat -> j<>20%nat -> j<>21%nat ->
  locals (topPlaceState sa s) j=locals s j.
Proof.
  intros A0 A1 B0 B1; unfold topPlaceState; destruct (U (locals s 7)<=?U (locals s 14)); [reflexivity|].
  destruct (eqb (locals s 12) (locals s 3)); [reflexivity|].
  rewrite mark_range_other by assumption; reflexivity.
Qed.
Print Assumptions top_place_model.
End AguaLArenaGrowPlaceModel.
