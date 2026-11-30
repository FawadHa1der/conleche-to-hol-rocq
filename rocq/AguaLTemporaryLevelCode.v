(** Exact original temporary-level allocation and level-node dispatch.
    Temporary triples use array 192 and its separate control counter. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaLevelColumnCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaLevelColumnCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTemporaryLevelCode.
Definition temporaryLevelAllocBody:=
 Seq(Assign 3(Ld64 1(Const(W 192))))
 (Seq(Ite(COr(Compare Ne(Binary BShr(Var 3)(Const(W 40)))(Const(W 0)))
             (Compare Ule(Len64 192)(Binary BAdd(Var 3)(Const(W 2)))))(Stop(Const(W 0)))Skip)
 (Seq(St64 192(Var 3)(Var 0))
 (Seq(St64 192(Binary BAdd(Var 3)(Const(W 1)))(Var 1))
 (Seq(St64 192(Binary BAdd(Var 3)(Const(W 2)))(Var 2))
 (Seq(St64 1(Const(W 192))(Binary BAdd(Var 3)(Const(W 3))))
 (Return[Binary BAdd(Var 3)(Const(W 4294967296))])))))).
Definition exactTemporaryLevelAlloc:=FunDecl 3 4 temporaryLevelAllocBody.
Definition temporaryLevelMemory m top tag left right:=
 set64(set64(set64(set64 m(tier0 192)top tag)(tier0 192)(add top(W 1))left)
 (tier0 192)(add top(W 2))right)(tier0 1)(W 192)(add top(W 3)).
Definition levelNodeCheck count:=Ite(Compare Ule(Ld64 1(Binary BAdd(Const(W count))(Var 3)))(Var 4))(Stop(Const(W 0)))Skip.
Definition levelNodeCase tag count payload:=Ite(Compare Eq(Var 2)(Const(W tag)))(Seq(levelNodeCheck count)(Return payload))Skip.
Definition temporaryLevelNodeBody:=
 Seq(Assign 1(Binary BSub(Var 0)(Const(W 4294967296))))
 (Seq(Ite(Compare Ult(Ld64 1(Const(W 192)))(Binary BAdd(Var 1)(Const(W 3))))(Stop(Const(W 0)))Skip)
 (Return[Ld64 192(Var 1);Ld64 192(Binary BAdd(Var 1)(Const(W 1)));Ld64 192(Binary BAdd(Var 1)(Const(W 2)))])).
Definition arenaLevelNodeBody table:=
 Seq(Assign 2(Ldc table(handleTagExpr(Var 0))))
 (Seq(Assign 3(handleTierExpr(Var 0)))
 (Seq(Assign 4(handleIndexExpr(Var 0)))
 (Seq(Ite(CAnd(Compare Ne(Var 3)(Const(W 0)))(Compare Eq(Ld64 1(Const(W 1)))(Const(W 0))))(Stop(Const(W 0)))Skip)
 (Seq(levelNodeCase 0 8[Const(W 0);Const(W 0);Const(W 0)])
 (Seq(levelNodeCase 1 6[Const(W 1);Ld64T 6(Var 3)(Var 4);Const(W 0)])
 (Seq(levelNodeCase 2 10[Const(W 2);Ld32H 10(Var 3)(Var 4)false;Ld32H 10(Var 3)(Var 4)true])
 (Seq(levelNodeCase 3 12[Const(W 3);Ld32H 12(Var 3)(Var 4)false;Ld32H 12(Var 3)(Var 4)true])
 (Seq(levelNodeCase 4 14[Const(W 4);Ld64T 14(Var 3)(Var 4);Const(W 0)])
 (Stop(Const(W 0))))))))))).
Definition levelNodeBody table:=Seq(Ite(Compare Ne(Binary BShr(Var 0)(Const(W 32)))(Const(W 0)))temporaryLevelNodeBody Skip)(arenaLevelNodeBody table).
Definition exactLevelNode table:=FunDecl 1 5(levelNodeBody table).
End AguaLTemporaryLevelCode.
