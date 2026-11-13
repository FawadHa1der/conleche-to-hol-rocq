(** Exact live/non-tombstone rehash branch and old-region loop. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemoMoveCode.
Import X64Words X64CompilerBin AguaL AguaLArenaMemoMoveCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoRehashCode.
Definition memoRehashCond array := CAnd
  (Compare Eq (Ld64 array memoMoveOldIndex) (Var 6))
  (Compare Ne (Ld64 array (Binary BAdd memoMoveOldIndex (Const (W 1)))) (Const (W 18446744073709551615))).
Definition memoRehashAdvance := Assign 3 (Binary BAdd (Var 3) (Const (W 1))).
Definition memoRehashStep array := Seq (Ite (memoRehashCond array) (memoMoveBlock array) Skip) memoRehashAdvance.
Definition memoRehashLoop array := While (Compare Ult (Var 3) (Var 7)) (memoRehashStep array).
End AguaLArenaMemoRehashCode.
