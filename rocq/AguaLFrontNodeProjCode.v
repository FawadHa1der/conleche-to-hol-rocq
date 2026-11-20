(** Exact projection node: a source-index sentinel guard followed by real
    name and expression ID reads, and the actual projection constructor. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNodeProjCode.
Definition nodeProjBody nameGet exprGet mkName:=
 Seq(Ite(Compare Eq(Var 1)(Const(W 18446744073709551615)))(Stop(Const(W 580)))Skip)
 (Seq(Call[3%nat]nameGet[Var 0])
 (Seq(Call[4%nat]exprGet[Var 2])
 (Seq(Call[5%nat]mkName[Var 3;Var 1;Var 4])(Return[Var 5])))).
Definition exactNodeProj nameGet exprGet mkName:=FunDecl 3 6(nodeProjBody nameGet exprGet mkName).
End AguaLFrontNodeProjCode.
