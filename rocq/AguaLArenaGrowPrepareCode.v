(** Exact ktopP source and the value-level home/probe model used by the sweep. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLArenaGrowHash AguaLArenaGrowUpCode AguaLArenaGrowUpModel AguaLArenaGrowPlaceCode.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLArenaGrowHash AguaLArenaGrowUpCode AguaLArenaGrowUpModel AguaLArenaGrowPlaceCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowPrepareCode.
Definition topKey sa := Assign 10 (Ld64T sa (Var 0) (Binary BAdd (growSlotAddress 3) (Const (W 1)))).
Definition topHomeExpr := Binary BMulHi
  (Binary BXor (Binary BMul (Var 11) (Const golden))
    (Binary BShr (Binary BMul (Var 11) (Const golden)) (Const (W 32)))) (Var 1).
Definition topReadyCode sa kind := Seq (topKey sa) (Seq (growHashCode kind) (Assign 12 topHomeExpr)).
Definition topPrepare sa kind := Seq (topKey sa) (Seq (growHashCode kind)
  (Seq (Assign 12 topHomeExpr) (Ite (Compare Ult (Var 3) (Var 12)) (upBlock sa) (Assign 7 (Var 9))))).
Definition topKeyWord sa s := readWord (heap s) (tierA sa (locals s 0)) (add (growSlotWord s 3) (W 1)).
Definition topHomeWord sa kind s := home (growthHash kind (topKeyWord sa s)) (locals s 1).
Definition topReadyState sa kind s := setLoc (growHashState kind (setLoc s 10 (topKeyWord sa s))) 12 (topHomeWord sa kind s).
Definition topTarget sa kind s := if U (locals s 3)<?U (topHomeWord sa kind s) then
  upProbe (heap s) (tierA sa (locals s 0)) (locals s 5) (locals s 1) (locals s 14) (topHomeWord sa kind s)
  else topHomeWord sa kind s.
Definition topTestValue sa kind s := if U (locals s 3)<?U (topHomeWord sa kind s) then
  upRead (heap s) (tierA sa (locals s 0)) (locals s 5) (topTarget sa kind s) else locals s 9.
End AguaLArenaGrowPrepareCode.
