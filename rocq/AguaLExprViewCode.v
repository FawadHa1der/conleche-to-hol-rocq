(** Exact original expression-view dispatch, retaining checked loads, the
    scratch-open guard, and the special wide application index. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaLevelColumnCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaLevelColumnCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLExprViewCode.
Definition exprViewCheck count :=
 Ite (Compare Ule (Ld64 1 (Binary BAdd (Const(W count))(Var 2))) (Var 3)) (Stop(Const(W 0))) Skip.
Definition exprViewCase tag count fields :=
 Ite (Compare Eq (Var 1)(Const(W tag))) (Seq(exprViewCheck count)(Return fields)) Skip.
Definition exprViewWide :=
 Ite (Compare Eq (Var 1)(Const(W 4)))
 (Seq(Assign 3(Binary BAnd(Binary BAdd(Const(W 1073741824))(Var 0))(Const(W 2147483647))))
 (Seq(exprViewCheck 4)(Return[Const(W 4);Ld32H 4(Var 2)(Var 3)false;Ld32H 4(Var 2)(Var 3)true;Const(W 0)]))) Skip.
Definition exprViewCases :=
 Seq(exprViewCase 0 22[Const(W 0);Ld64T 22(Var 2)(Var 3);Const(W 0);Const(W 0)])
 (Seq(exprViewCase 1 26[Const(W 1);Ld64T 25(Var 2)(Binary BMul(Var 3)(Const(W 2)));Ld64T 25(Var 2)(Binary BAdd(Binary BMul(Var 3)(Const(W 2)))(Const(W 1)));Const(W 0)])
 (Seq(exprViewCase 2 16[Const(W 2);Ld64T 16(Var 2)(Var 3);Const(W 0);Const(W 0)])
 (Seq(exprViewCase 3 18[Const(W 3);Ld32H 18(Var 2)(Var 3)false;Ld32H 18(Var 2)(Var 3)true;Const(W 0)])
 (Seq exprViewWide
 (Seq(exprViewCase 5 28[Const(W 5);Ld32H 27(Var 2)(Var 3)false;Ld32H 27(Var 2)(Var 3)true;Const(W 0)])
 (Seq(exprViewCase 6 30[Const(W 6);Ld32H 29(Var 2)(Var 3)false;Ld32H 29(Var 2)(Var 3)true;Const(W 0)])
 (Seq(exprViewCase 7 20[Const(W 7);Ld32H 20(Var 2)(Binary BMul(Var 3)(Const(W 2)))false;Ld32H 20(Var 2)(Binary BMul(Var 3)(Const(W 2)))true;Ld64T 20(Var 2)(Binary BAdd(Binary BMul(Var 3)(Const(W 2)))(Const(W 1)))])
 (Seq(exprViewCase 8 2[Const(W 8);Const(W 0);Const(W 0);Const(W 0)])
 (Seq(exprViewCase 9 32[Const(W 9);Ld32H 31(Var 2)(Binary BMul(Var 3)(Const(W 2)))false;Ld64T 31(Var 2)(Binary BAdd(Binary BMul(Var 3)(Const(W 2)))(Const(W 1)));Ld32H 31(Var 2)(Binary BMul(Var 3)(Const(W 2)))true])
 (Stop(Const(W 0)))))))))))).
Definition exprViewHead table tail :=
 Seq(Assign 1(Ldc table(handleTagExpr(Var 0))))
 (Seq(Assign 2(handleTierExpr(Var 0)))
 (Seq(Assign 3(handleIndexExpr(Var 0)))
 (Seq(Ite(Compare Ult(Const(W 4294967295))(Var 0))(Stop(Const(W 0)))Skip)
 (Seq(Ite(CAnd(Compare Ne(Var 2)(Const(W 0)))(Compare Eq(Ld64 1(Const(W 1)))(Const(W 0))))(Stop(Const(W 0)))Skip)tail)))).
Definition exactExprView table := FunDecl 1 4(exprViewHead table exprViewCases).
Definition exprViewState table s := setLoc(setLoc(setLoc s 1(handleTagWord table(locals s 0)))2(handleTierWord(locals s 0)))3(handleIndexWord(locals s 0)).
End AguaLExprViewCode.
