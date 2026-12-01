(** Literal checked reserved-name byte copy, before name interning. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Unset Implicit Arguments.
Module AguaLRomPutCode.
Definition romPutCopy:=
 Seq(Copy8W(Tier 0(Var 4))(Var 5)(ArrBytes 244)(Var 0)(Var 1))
 (Seq(St64 1(Const(W 0))(Binary BAdd(Var 2)(Var 1)))(Return[Var 2])).
Definition romPutRoom:=
 Seq(Ite(Compare Ult(Len64T 0(Var 4))(Var 5))(Stop(Const(W 0)))Skip)
 (Seq(Ite(Compare Ult(Binary BSub(Len64T 0(Var 4))(Var 5))(Var 1))(Stop(Const(W 0)))Skip)romPutCopy).
Definition romPutAllocate:=
 Seq(Assign 2(Ld64 1(Const(W 0))))
 (Seq(Assign 4(Binary BShr(Var 2)(Const(W 40))))
 (Seq(Assign 5(Binary BAnd(Var 2)(Const(W 1099511627775))))romPutRoom)).
Definition romPutBody classes:=
 Seq(Ite(COr(Compare Ult(Len8 244)(Binary BAdd(Var 0)(Var 1)))
 (Compare Ult(Binary BAdd(Var 0)(Var 1))(Var 0)))(Stop(Const(W 0)))Skip)
 (Seq(Assign 6(Binary BAdd(Var 0)(Var 1)))
 (Seq(Scan8 3(ArrBytes 244)(Var 0)(Var 6)classes)
 (Seq(Ite(Compare Ne(Var 3)(Var 6))(Stop(Const(W 0)))Skip)romPutAllocate))).
Definition exactRomPut classes:=FunDecl 2 7(romPutBody classes).
End AguaLRomPutCode.
