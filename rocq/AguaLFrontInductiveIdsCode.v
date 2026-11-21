(** Exact original constructor-ID list loader. Its permissive byte scan
    allocates a contiguous workspace vector and rejects invalid scalar IDs. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveIdsCode.
Definition indIdsFinish:=Return[Var 2;Var 3].
Definition indIdsNumber numName readName pushName:=Seq(Call[5%nat]numName[Var 1])
 (Seq(Ite(Compare Ule(Var 5)(Var 1))(Stop(Const(W 0)))Skip)
 (Seq(Call[6%nat]readName[Var 1;Var 5])
 (Seq(Ite(Compare Eq(Var 6)(Const(W 18446744073709551615)))(Stop(Const(W 580)))Skip)
 (Seq(Call[6%nat]pushName[Var 6])
 (Seq(Assign 3(Binary BAdd(Var 3)(Const(W 1))))(Assign 1(Var 5))))))).
Definition indIdsIteration numName readName pushName:=Seq
 (Ite(Compare Ule(Len8 243)(Var 1))indIdsFinish Skip)
 (Seq(Assign 4(Ld8 243(Var 1)))
 (Seq(Ite(Compare Eq(Var 4)(Const(W 93)))indIdsFinish Skip)
 (Ite(CAnd(Compare Ule(Const(W 48))(Var 4))(Compare Ule(Var 4)(Const(W 57))))
 (indIdsNumber numName readName pushName)(Assign 1(Binary BAdd(Var 1)(Const(W 1))))))).
Definition indIdsLoop numName readName pushName:=While(Compare Eq(Const(W 0))(Const(W 0)))
 (indIdsIteration numName readName pushName).
Definition indIdsBody allocate numName readName pushName:=Seq(Call[2%nat]allocate[Const(W 0)])
 (Seq(Assign 1(Binary BAdd(Var 0)(Const(W 1))))
 (Seq(indIdsLoop numName readName pushName)(Return[Const(W 0);Const(W 0)]))).
Definition exactIndIds allocate numName readName pushName:=FunDecl 1 7(indIdsBody allocate numName readName pushName).
End AguaLFrontInductiveIdsCode.
