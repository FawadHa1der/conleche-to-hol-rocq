(** Exact source syntax of the decimal natural literal allocator. Both child
    calls, pool capacity guards, final allocation publication and return remain. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecCode.
Definition natDecFinish:=Seq(St64 1(Const(W 0))(Binary BAdd(Var 2)(Var 3)))(Return[Var 2;Var 3]).
Definition natDecAppend:=Ite(Compare Ne(Var 8)(Const(W 0)))
 (Seq(Ite(Compare Ule(Len64T 0(Var 9))(Binary BAdd(Var 10)(Var 3)))(Stop(Const(W 0)))Skip)
 (Seq(St64T 0(Var 9)(Binary BAdd(Var 10)(Var 3))(Var 8))(Assign 3(Binary BAdd(Var 3)(Const(W 1))))))Skip.
Definition natDecCalculate chunkName madName:=Seq(Call[6%nat;7%nat]chunkName[Var 4;Var 5])
 (Seq(Call[8%nat]madName[Var 2;Var 3;Var 7;Var 6])
 (Seq natDecAppend(Assign 4(Binary BAdd(Var 4)(Var 5))))).
Definition natDecIteration chunkName madName:=Seq(Assign 5(Binary BSub(Var 1)(Var 4)))
 (Seq(Ite(Compare Ult(Const(W 19))(Var 5))(Assign 5(Const(W 19)))Skip)(natDecCalculate chunkName madName)).
Definition natDecLoop chunkName madName:=While(Compare Ult(Var 4)(Var 1))(natDecIteration chunkName madName).
Definition exactNatDec chunkName madName:=FunDecl 2 11
 (Seq(Assign 2(Ld64 1(Const(W 0))))
 (Seq(Assign 9(Binary BShr(Var 2)(Const(W 40))))
 (Seq(Assign 10(Binary BAnd(Var 2)(Const(W 1099511627775))))
 (Seq(Ite(Compare Ult(Len64T 0(Var 9))(Var 10))(Stop(Const(W 0)))Skip)
 (Seq(Assign 4(Var 0))(Seq(natDecLoop chunkName madName)natDecFinish)))))).
End AguaLFrontNatDecCode.
