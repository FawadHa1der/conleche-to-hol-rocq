(** Exact ls_node read: original tag, scratch and count checks remain in the
    body, followed by both checked words of the selected CLevels record. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaLevelColumnCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaLevelColumnCode.
Unset Implicit Arguments.
Module AguaLArenaUniverseListNodeCode.
Definition exactUniverseListNode table:=FunDecl 1 3
 (Seq(Ite(Compare Ne(Ldc table(handleTagExpr(Var 0)))(Const(W 0)))(Stop(Const(W 0)))Skip)
 (Seq(Assign 1(handleTierExpr(Var 0)))
 (Seq(Assign 2(handleIndexExpr(Var 0)))
 (Seq(Ite(CAnd(Compare Ne(Var 1)(Const(W 0)))(Compare Eq(Ld64 1(Const(W 1)))(Const(W 0))))(Stop(Const(W 0)))Skip)
 (Seq(Ite(Compare Ule(Ld64 1(Binary BAdd(Const(W 40))(Var 1)))(Var 2))(Stop(Const(W 0)))Skip)
 (Return[Ld64T 39(Var 1)(Binary BMul(Var 2)(Const(W 3)));
         Ld64T 39(Var 1)(Binary BAdd(Binary BMul(Var 2)(Const(W 3)))(Const(W 1)))])))))).
End AguaLArenaUniverseListNodeCode.
