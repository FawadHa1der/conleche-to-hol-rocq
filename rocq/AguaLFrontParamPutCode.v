(** Exact original lp_put: append resolved source name handles to the
    declaration parameter vector in array 68, preserving source scan order. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamPutCode.
Definition paramPutFinish:=Seq(St64 68(Const(W 0))(Binary BAdd(Var 2)(Var 3)))(Return[Var 2;Var 3]).
Definition paramPutAddress:=Binary BAdd(Binary BAdd(Const(W 1))(Var 2))(Var 3).
Definition paramPutAppend:=Seq
 (Ite(Compare Ule(Len64 68)paramPutAddress)(Stop(Const(W 556)))Skip)
 (Seq(St64 68 paramPutAddress(Var 7))
 (Seq(Assign 3(Binary BAdd(Var 3)(Const(W 1))))(Assign 1(Var 5)))).
Definition paramPutNumber numName readName getName:=Seq(Call[5%nat]numName[Var 1])
 (Seq(Ite(Compare Ule(Var 5)(Var 1))paramPutFinish Skip)
 (Seq(Call[6%nat]readName[Var 1;Var 5])
 (Seq(Ite(Compare Eq(Var 6)(Const(W 18446744073709551615)))(Stop(Const(W 580)))Skip)
 (Seq(Call[7%nat]getName[Var 6])paramPutAppend)))).
Definition paramPutIteration numName readName getName:=Seq
 (Ite(Compare Ule(Len8 243)(Var 1))paramPutFinish Skip)
 (Seq(Assign 4(Ld8 243(Var 1)))
 (Seq(Ite(Compare Eq(Var 4)(Const(W 93)))paramPutFinish Skip)
 (Ite(CAnd(Compare Ule(Const(W 48))(Var 4))(Compare Ule(Var 4)(Const(W 57))))
 (paramPutNumber numName readName getName)(Assign 1(Binary BAdd(Var 1)(Const(W 1))))))).
Definition paramPutLoop numName readName getName:=While(Compare Eq(Const(W 0))(Const(W 0)))
 (paramPutIteration numName readName getName).
Definition paramPutBody numName readName getName:=Seq
 (Ite(Compare Eq(Len64 68)(Const(W 0)))(Stop(Const(W 0)))Skip)
 (Seq(Assign 2(Ld64 68(Const(W 0))))
 (Seq(Assign 1(Binary BAdd(Var 0)(Const(W 1))))
 (Seq(paramPutLoop numName readName getName)(Return[Const(W 0);Const(W 0)])))).
Definition exactParamPut numName readName getName:=FunDecl 1 8(paramPutBody numName readName getName).
End AguaLFrontParamPutCode.
