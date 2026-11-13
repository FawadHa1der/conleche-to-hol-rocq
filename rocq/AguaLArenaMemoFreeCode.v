(** Exact free-slot search used inside memo growth. A duplicate live key
    aborts; exhaustion is checked after the loop before the absolute slot is formed. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaSlots.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFreeCode.
Definition memoFreeIndex := Binary BMul (Binary BAdd (Var 7) (Var 4)) (Const (W 4)).
Definition memoFreeKeys array := CAnd
  (Compare Eq (Ld64 array (Binary BAdd memoFreeIndex (Const (W 1)))) (Var 10))
  (Compare Eq (Ld64 array (Binary BAdd memoFreeIndex (Const (W 2)))) (Var 11)).
Definition memoFreeAdvance := Seq
  (Assign 4 (Binary BMul (Binary BAdd (Var 4) (Const (W 1)))
    (CmpW Ult (Binary BAdd (Var 4) (Const (W 1))) (Var 8))))
  (Assign 9 (Binary BAdd (Var 9) (Const (W 1)))).
Definition memoFreeStep array := Seq (Ite (memoFreeKeys array) (Stop (Const (W 0))) Skip) memoFreeAdvance.
Definition memoFreeLoop array := While
  (CAnd (Compare Ult (Var 9) (Var 8)) (Compare Eq (Ld64 array memoFreeIndex) (Var 6))) (memoFreeStep array).
Definition memoFreeHash := Seq (Assign 4 (Binary BMul (Var 11) (Const golden)))
  (Seq (Assign 4 (Binary BMul (Binary BAdd (Var 4) (Var 10)) (Const golden)))
  (Seq (Assign 4 (Binary BMulHi (Var 4) (Var 8))) (Assign 9 (Const (W 0))))).
Definition memoFreeFinish := Seq (Ite (Compare Ule (Var 8) (Var 9)) (Stop (Const (W 0))) Skip)
  (Assign 4 (Binary BAdd (Var 7) (Var 4))).
Definition memoFreeBlock array := Seq (Assign 4 (Binary BMul (Var 11) (Const golden)))
  (Seq (Assign 4 (Binary BMul (Binary BAdd (Var 4) (Var 10)) (Const golden)))
  (Seq (Assign 4 (Binary BMulHi (Var 4) (Var 8)))
  (Seq (Assign 9 (Const (W 0))) (Seq (memoFreeLoop array) memoFreeFinish)))).
End AguaLArenaMemoFreeCode.
