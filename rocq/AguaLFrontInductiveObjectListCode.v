(** Exact original object-list loop, including empty allocation, optional
    constructor flags, nested object calls, progress checks and byte skips. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveObjectListCode.
Definition indObjectListFlags:=Ite(Compare Eq(Var 1)(Const(W 1)))
 (Seq(St64 70(Binary BAdd(Var 7)(Const(W 6)))(Const(W 0)))
 (St64 70(Binary BAdd(Var 7)(Const(W 8)))(Const(W 0))))Skip.
Definition indObjectListAppend:=
 Seq(Call[7%nat]"fld_alloc"[Var 1;Var 8])
 (Seq indObjectListFlags
 (Seq(Call[6%nat]"ind_obj"[Var 2;Var 1;Var 7])
 (Seq(Ite(Compare Ule(Var 6)(Var 2))(Stop(Const(W 0)))Skip)
 (Seq(Assign 4(Binary BAdd(Var 4)(Const(W 1))))(Assign 2(Var 6)))))).
Definition indObjectListIteration:=
 Seq(Ite(Compare Ule(Len8 243)(Var 2))(Stop(Const(W 0)))Skip)
 (Seq(Assign 5(Ld8 243(Var 2)))
 (Seq(Ite(Compare Eq(Var 5)(Const(W 93)))
 (Return[Var 3;Var 4;Binary BAdd(Var 2)(Const(W 1))])Skip)
 (Ite(Compare Eq(Var 5)(Const(W 123)))indObjectListAppend(Assign 2(Binary BAdd(Var 2)(Const(W 1))))))).
Definition indObjectListLoop:=While(Compare Eq(Const(W 0))(Const(W 0)))indObjectListIteration.
Definition indObjectListBody:=
 Seq(Ite(Compare Ule(Len8 243)(Var 0))(Stop(Const(W 0)))Skip)
 (Seq(Ite(Compare Ne(Ld8 243(Var 0))(Const(W 91)))(Stop(Const(W 0)))Skip)
 (Seq(Call[8%nat]"ind_size"[Var 1])
 (Seq(Call[3%nat]"fld_alloc"[Var 1;Const(W 0)])
 (Seq(Assign 2(Binary BAdd(Var 0)(Const(W 1))))
 (Seq indObjectListLoop(Return[Const(W 0);Const(W 0);Const(W 0)])))))).
Definition exactIndObjectList:=FunDecl 2 9 indObjectListBody.
End AguaLFrontInductiveObjectListCode.
