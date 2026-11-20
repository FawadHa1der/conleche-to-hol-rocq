(** Exact original ls_put. The source scans bracket contents, resolves each
    decimal ID through level_get, and appends the resulting handles to POOL. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePutCode.
Definition universePutFinish:=Seq(St64 1(Const(W 0))(Binary BAdd(Var 2)(Var 3)))(Return[Var 2;Var 3]).
Definition universePutAppend:=Seq
 (Ite(Compare Ule(Len64T 0(Var 8))(Binary BAdd(Var 9)(Var 3)))(Stop(Const(W 0)))Skip)
 (Seq(St64T 0(Var 8)(Binary BAdd(Var 9)(Var 3))(Var 7))
 (Seq(Assign 3(Binary BAdd(Var 3)(Const(W 1))))(Assign 1(Var 5)))).
Definition universePutNumber numName readName getName:=Seq(Call[5%nat]numName[Var 1])
 (Seq(Ite(Compare Ule(Var 5)(Var 1))universePutFinish Skip)
 (Seq(Call[6%nat]readName[Var 1;Var 5])
 (Seq(Ite(Compare Eq(Var 6)(Const(W 18446744073709551615)))(Stop(Const(W 580)))Skip)
 (Seq(Call[7%nat]getName[Var 6])universePutAppend)))).
Definition universePutIteration numName readName getName:=Seq
 (Ite(Compare Ule(Len8 243)(Var 1))universePutFinish Skip)
 (Seq(Assign 4(Ld8 243(Var 1)))
 (Seq(Ite(Compare Eq(Var 4)(Const(W 93)))universePutFinish Skip)
 (Ite(CAnd(Compare Ule(Const(W 48))(Var 4))(Compare Ule(Var 4)(Const(W 57))))
 (universePutNumber numName readName getName)(Assign 1(Binary BAdd(Var 1)(Const(W 1))))))).
Definition universePutLoop numName readName getName:=While(Compare Eq(Const(W 0))(Const(W 0)))
 (universePutIteration numName readName getName).
Definition universePutBody numName readName getName:=Seq(Assign 2(Ld64 1(Const(W 0))))
 (Seq(Assign 8(Binary BShr(Var 2)(Const(W 40))))
 (Seq(Assign 9(Binary BAnd(Var 2)(Const(W 1099511627775))))
 (Seq(Ite(Compare Ult(Len64T 0(Var 8))(Var 9))(Stop(Const(W 0)))Skip)
 (Seq(Assign 1(Binary BAdd(Var 0)(Const(W 1))))
 (Seq(universePutLoop numName readName getName)(Return[Const(W 0);Const(W 0)])))))).
Definition exactUniversePut numName readName getName:=FunDecl 1 10(universePutBody numName readName getName).
End AguaLFrontUniversePutCode.
