(** Exact kprobeL source with the real checked reads, wrap expression and
    budget abort; the reinsertion model is not a machine primitive. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaGrowPlaceCode.
Import X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaGrowPlaceCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertProbeCode.
Definition reinsertProbeGuard sa := CAnd (Compare Ne (Var 12) (Var 3))
  (CAnd (Compare Ult (Var 14) (Ld64T sa (Var 0) (growSlotAddress 12)))
    (Compare Ult (Ld64T sa (Var 0) (growSlotAddress 12)) (Const (W 9223372036854775808)))).
Definition reinsertAdvance := Seq
  (Assign 12 (Binary BMul (Binary BAdd (Var 12) (Const (W 1)))
    (CmpW Ult (Binary BAdd (Var 12) (Const (W 1))) (Var 1))))
  (Assign 13 (Binary BAdd (Var 13) (Const (W 1)))).
Definition reinsertProbeBody := Seq
  (Ite (Compare Ule (Var 1) (Var 13)) (Stop (Const (W 0))) Skip) reinsertAdvance.
Definition reinsertProbeLoop sa := While (reinsertProbeGuard sa) reinsertProbeBody.
Definition reinsertAdvanceState s := setLoc (setLoc s 12 (probeNext (locals s 1) (locals s 12)))
  13 (add (locals s 13) (W 1)).
End AguaLArenaReinsertProbeCode.
