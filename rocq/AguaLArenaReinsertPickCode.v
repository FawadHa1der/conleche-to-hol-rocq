(** Exact kpickB source: spend the reinsertion budget, unmark the entry,
    read its key, compute the concrete hash/home and reset the probe count. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaGrowHash AguaLArenaGrowPrepareCode.
Import X64Words X64CompilerBin AguaL AguaLArenaGrowHash AguaLArenaGrowPrepareCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertPickCode.
Definition pickHead := Seq (Ite (Compare Eq (Var 8) (Const (W 0))) (Stop (Const (W 0))) Skip)
  (Seq (Assign 8 (Binary BSub (Var 8) (Const (W 1))))
    (Assign 9 (Binary BSub (Var 9) (Const (W 9223372036854775808))))).
Definition pickHeadState s := setLoc (setLoc s 8 (sub (locals s 8) (W 1))) 9
  (sub (locals s 9) (W 9223372036854775808)).
Definition pickBody sa kind := Seq (Ite (Compare Eq (Var 8) (Const (W 0))) (Stop (Const (W 0))) Skip)
  (Seq (Assign 8 (Binary BSub (Var 8) (Const (W 1))))
  (Seq (Assign 9 (Binary BSub (Var 9) (Const (W 9223372036854775808))))
  (Seq (topKey sa) (Seq (growHashCode kind) (Seq (Assign 12 topHomeExpr) (Assign 13 (Const (W 0)))))))).
Definition pickState sa kind s := setLoc (topReadyState sa kind (pickHeadState s)) 13 (W 0).
End AguaLArenaReinsertPickCode.
