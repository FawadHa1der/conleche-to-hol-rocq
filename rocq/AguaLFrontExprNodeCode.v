(** Exact original expr_node dispatcher, including the bvar overflow guard
    and all real constructor/lookup calls. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontExprNodeCode.
Definition exprNodeReturn name args:=Seq(Call[5%nat]name args)(Return[Var 5]).
Definition exprNodeBvar bvarName:=
 Seq(Ite(Compare Eq(Var 1)(Const(W 18446744073709551615)))(Stop(Const(W 580)))Skip)
 (exprNodeReturn bvarName[Var 1]).
Definition exprNodeSort levelName sortName:=Seq(Call[4%nat]levelName[Var 1])(exprNodeReturn sortName[Var 4]).
Definition exprNodeBody bvarName levelName sortName binName letName projName constName litName strName:=
 Seq(Ite(Compare Eq(Var 0)(Const(W 8)))(exprNodeBvar bvarName)Skip)
 (Seq(Ite(Compare Eq(Var 0)(Const(W 9)))(exprNodeSort levelName sortName)Skip)
 (Seq(Ite(COr(Compare Eq(Var 0)(Const(W 10)))(COr(Compare Eq(Var 0)(Const(W 11)))(Compare Eq(Var 0)(Const(W 12)))))
 (exprNodeReturn binName[Var 0;Var 1;Var 2])Skip)
 (Seq(Ite(Compare Eq(Var 0)(Const(W 13)))(exprNodeReturn letName[Var 1;Var 2;Var 3])Skip)
 (Seq(Ite(Compare Eq(Var 0)(Const(W 14)))(exprNodeReturn projName[Var 1;Var 2;Var 3])Skip)
 (Seq(Ite(Compare Eq(Var 0)(Const(W 15)))(exprNodeReturn constName[Var 1;Var 2])Skip)
 (Seq(Ite(Compare Eq(Var 0)(Const(W 16)))(exprNodeReturn litName[Var 2;Var 3])Skip)
 (Seq(Ite(Compare Eq(Var 0)(Const(W 17)))(exprNodeReturn strName[Var 2;Var 3])Skip)(Stop(Const(W 0)))))))))).
Definition exactExprNode bvarName levelName sortName binName letName projName constName litName strName:=
 FunDecl 4 6(exprNodeBody bvarName levelName sortName binName letName projName constName litName strName).
End AguaLFrontExprNodeCode.
