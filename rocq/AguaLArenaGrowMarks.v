(** Exact kdefB source and its two deferred-entry ranges. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowMarks.
Record markRanges := MarkRanges { rangeA0:word; rangeA1:word; rangeB0:word; rangeB1:word }.
Definition rangesOf s := MarkRanges (locals s 18) (locals s 19) (locals s 20) (locals s 21).
Definition addMark n i ranges :=
  if U (mul i (W 2))<?U n then
    MarkRanges i (if eqb (rangeA1 ranges) (W 0) then add i (W 1) else rangeA1 ranges)
      (rangeB0 ranges) (rangeB1 ranges)
  else MarkRanges (rangeA0 ranges) (rangeA1 ranges) i
    (if eqb (rangeB1 ranges) (W 0) then add i (W 1) else rangeB1 ranges).
Definition markRangeCode := Ite (Compare Ult (Binary BMul (Var 3) (Const (W 2))) (Var 2))
  (Seq (Ite (Compare Eq (Var 19) (Const (W 0))) (Assign 19 (Binary BAdd (Var 3) (Const (W 1)))) Skip)
    (Assign 18 (Var 3)))
  (Seq (Ite (Compare Eq (Var 21) (Const (W 0))) (Assign 21 (Binary BAdd (Var 3) (Const (W 1)))) Skip)
    (Assign 20 (Var 3))).
Definition markRangeState s :=
  if U (mul (locals s 3) (W 2))<?U (locals s 2) then
    setLoc (if eqb (locals s 19) (W 0) then setLoc s 19 (add (locals s 3) (W 1)) else s) 18 (locals s 3)
  else setLoc (if eqb (locals s 21) (W 0) then setLoc s 21 (add (locals s 3) (W 1)) else s) 20 (locals s 3).
Local Opaque U W add mul.
Theorem mark_range_run p k s : step p k markRangeCode s=Ok (Normal,markRangeState s).
Proof.
  cbn [markRangeCode step evalC evalE evalCmp evalBin bind]; unfold markRangeState.
  destruct (U (mul (locals s 3) (W 2))<?U (locals s 2)),
    (eqb (locals s 19) (W 0)),(eqb (locals s 21) (W 0)); reflexivity.
Qed.
Theorem mark_range_model s : rangesOf (markRangeState s)=addMark (locals s 2) (locals s 3) (rangesOf s).
Proof.
  unfold markRangeState,addMark; cbn [rangesOf rangeA0 rangeA1 rangeB0 rangeB1].
  destruct (U (mul (locals s 3) (W 2))<?U (locals s 2)),
    (eqb (locals s 19) (W 0)),(eqb (locals s 21) (W 0)); reflexivity.
Qed.
Theorem mark_range_heap s : heap (markRangeState s)=heap s.
Proof.
  unfold markRangeState; destruct (U (mul (locals s 3) (W 2))<?U (locals s 2)),
    (eqb (locals s 19) (W 0)),(eqb (locals s 21) (W 0)); reflexivity.
Qed.
Theorem mark_range_other s j : j<>18%nat -> j<>19%nat -> j<>20%nat -> j<>21%nat ->
  locals (markRangeState s) j=locals s j.
Proof.
  intros A0 A1 B0 B1; unfold markRangeState;
    destruct (U (mul (locals s 3) (W 2))<?U (locals s 2)),
    (eqb (locals s 19) (W 0)),(eqb (locals s 21) (W 0));
    cbn [setLoc locals]; rewrite ?(proj2 (Nat.eqb_neq j 18) A0),?(proj2 (Nat.eqb_neq j 19) A1),
      ?(proj2 (Nat.eqb_neq j 20) B0),?(proj2 (Nat.eqb_neq j 21) B1); reflexivity.
Qed.
Print Assumptions mark_range_model.
End AguaLArenaGrowMarks.
