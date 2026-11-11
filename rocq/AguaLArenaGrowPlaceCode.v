(** Exact ktopQ source and its physical move/keep/mark state model. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaGrowMarks.
Import X64Words X64CompilerBin AguaL AguaLArenaGrowMarks.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowPlaceCode.
Definition growSlotAddress var := Binary BAdd (Var 5) (Binary BMul (Var var) (Const (W 2))).
Definition growSlotWord s var := add (locals s 5) (mul (locals s var) (W 2)).
Definition topPlace sa := Ite (Compare Ule (Var 7) (Var 14))
  (Seq (St64T sa (Var 0) (growSlotAddress 12) (Var 9))
    (Seq (St64T sa (Var 0) (Binary BAdd (growSlotAddress 12) (Const (W 1))) (Var 10))
      (St64T sa (Var 0) (growSlotAddress 3) (Const (W 0)))))
  (Ite (Compare Ne (Var 12) (Var 3))
    (Seq (St64T sa (Var 0) (growSlotAddress 3) (Binary BAdd (Var 9) (Const (W 9223372036854775808)))) markRangeCode) Skip).
Definition topMoveMemory sa s :=
  set64 (set64 (set64 (heap s) (tierA sa (locals s 0)) (growSlotWord s 12) (locals s 9))
    (tierA sa (locals s 0)) (add (growSlotWord s 12) (W 1)) (locals s 10))
    (tierA sa (locals s 0)) (growSlotWord s 3) (W 0).
Definition topMarkMemory sa s := set64 (heap s) (tierA sa (locals s 0)) (growSlotWord s 3)
  (add (locals s 9) (W 9223372036854775808)).
Definition topPlaceState sa s :=
  if U (locals s 7)<=?U (locals s 14) then setHeap s (topMoveMemory sa s)
  else if eqb (locals s 12) (locals s 3) then s
  else markRangeState (setHeap s (topMarkMemory sa s)).
End AguaLArenaGrowPlaceCode.
