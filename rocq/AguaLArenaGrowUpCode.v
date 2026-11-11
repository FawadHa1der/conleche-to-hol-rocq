(** Actual kupL/kupLoop source: scan upward without wrapping, through live
    unmarked entries, stopping before advancing beyond the top slot. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowUpCode.
Definition upAddress := Binary BAdd (Var 5) (Binary BMul (Var 12) (Const (W 2))).
Definition upAddressWord s := add (locals s 5) (mul (locals s 12) (W 2)).
Definition upLoad sa := Assign 7 (Ld64T sa (Var 0) upAddress).
Definition upGuard := CAnd (Compare Ult (Var 14) (Var 7))
  (CAnd (Compare Ult (Var 7) (Const (W 9223372036854775808)))
    (Compare Ult (Binary BAdd (Var 12) (Const (W 1))) (Var 1))).
Definition upBody sa := Seq (Assign 12 (Binary BAdd (Var 12) (Const (W 1)))) (upLoad sa).
Definition upLoop sa := While upGuard (upBody sa).
Definition upBlock sa := Seq (upLoad sa) (upLoop sa).
End AguaLArenaGrowUpCode.
