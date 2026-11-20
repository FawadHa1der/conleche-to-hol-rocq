(** Exact real apply_expr: freshness check, node construction, 32-bit
    handle check, then the real expression ID-table insertion. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyExprCode.
Definition applyExprFinish putName:=
 Seq(Ite(Compare Ule(Const(W 4294967296))(Var 6))(Stop(Const(W 0)))Skip)
 (Seq(Call[5%nat]putName[Var 1;Var 6])(Return[Const(W 0)])).
Definition applyExprNode nodeName putName:=Seq(Call[6%nat]nodeName[Var 0;Var 2;Var 3;Var 4])(applyExprFinish putName).
Definition applyExprBody freshName nodeName putName:=Seq(Call[5%nat]freshName[Var 1])(applyExprNode nodeName putName).
Definition exactApplyExpr freshName nodeName putName:=FunDecl 5 7(applyExprBody freshName nodeName putName).
End AguaLFrontApplyExprCode.
