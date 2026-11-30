(** Exact original name_rec_pre: recognize the three stored bytes "rec" and
    return the physical parent handle, retaining every original guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaLevelColumnCode AguaLExprViewCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaLevelColumnCode AguaLExprViewCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNameRecPrefixCode.
Definition nameRecPool offset:=Ld64T 0(Binary BShr offset(Const(W 40)))(Binary BAnd offset(Const(W 1099511627775))).
Definition nameRecBytes:=
 CAnd(Compare Eq(nameRecPool(Var 4))(Const(W 114)))
 (CAnd(Compare Eq(nameRecPool(Binary BAdd(Var 4)(Const(W 1))))(Const(W 101)))
 (Compare Eq(nameRecPool(Binary BAdd(Var 4)(Const(W 2))))(Const(W 99)))).
Definition nameRecString:=
 Seq(exprViewCheck 36)
 (Seq(Ite(Compare Ne(Ld64T 35(Var 2)(Binary BAdd(Binary BMul(Var 3)(Const(W 4)))(Const(W 2))))(Const(W 3)))
  (Return[Const(W 0);Const(W 0)])Skip)
 (Seq(Assign 4(Ld64T 35(Var 2)(Binary BAdd(Binary BMul(Var 3)(Const(W 4)))(Const(W 1)))))
 (Seq(Ite nameRecBytes(Return[Const(W 1);Ld64T 35(Var 2)(Binary BMul(Var 3)(Const(W 4)))])Skip)
 (Return[Const(W 0);Const(W 0)])))).
Definition nameRecCases:=
 Seq(exprViewCase 0 34[Const(W 0);Const(W 0)])
 (Seq(exprViewCase 2 38[Const(W 0);Const(W 0)])
 (Seq(Ite(Compare Ne(Var 1)(Const(W 1)))(Stop(Const(W 0)))Skip)nameRecString)).
Definition nameRecHead table tail:=
 Seq(Ite(Compare Ult(Const(W 4294967295))(Var 0))(Stop(Const(W 0)))Skip)
 (Seq(Assign 1(Ldc table(handleTagExpr(Var 0))))
 (Seq(Assign 2(handleTierExpr(Var 0)))
 (Seq(Assign 3(handleIndexExpr(Var 0)))
 (Seq(Ite(CAnd(Compare Ne(Var 2)(Const(W 0)))(Compare Eq(Ld64 1(Const(W 1)))(Const(W 0))))(Stop(Const(W 0)))Skip)tail)))).
Definition exactNameRecPrefix table:=FunDecl 1 5(nameRecHead table nameRecCases).
End AguaLNameRecPrefixCode.
