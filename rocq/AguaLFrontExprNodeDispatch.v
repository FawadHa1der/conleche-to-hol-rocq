(** Exact eight-group expr_node dispatch; selected branch executions and
    their errors are the actual interpreter results. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLTerminal AguaLFrontExprNodeCode AguaLFrontExprNodeTerminal.
Import ListNotations X64Words AguaL AguaLTerminal AguaLFrontExprNodeCode AguaLFrontExprNodeTerminal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontExprNodeDispatch.
Definition exprNodeDispatch p k bvarName levelName sortName binName letName projName constName litName strName s:=
 if eqb(locals s 0)(W 8)then step p k(exprNodeBvar bvarName)s else
 if eqb(locals s 0)(W 9)then step p k(exprNodeSort levelName sortName)s else
 if eqb(locals s 0)(W 10)||(eqb(locals s 0)(W 11)||eqb(locals s 0)(W 12))then
 step p k(exprNodeReturn binName[Var 0;Var 1;Var 2])s else
 if eqb(locals s 0)(W 13)then step p k(exprNodeReturn letName[Var 1;Var 2;Var 3])s else
 if eqb(locals s 0)(W 14)then step p k(exprNodeReturn projName[Var 1;Var 2;Var 3])s else
 if eqb(locals s 0)(W 15)then step p k(exprNodeReturn constName[Var 1;Var 2])s else
 if eqb(locals s 0)(W 16)then step p k(exprNodeReturn litName[Var 2;Var 3])s else
 if eqb(locals s 0)(W 17)then step p k(exprNodeReturn strName[Var 2;Var 3])s else Error(Aborted(W 0)).
Local Opaque word byte U W eqb exprNodeReturn exprNodeBvar exprNodeSort.
Theorem expr_node_dispatch p k bvarName levelName sortName binName letName projName constName litName strName s:
 step p k(exprNodeBody bvarName levelName sortName binName letName projName constName litName strName)s=
 exprNodeDispatch p k bvarName levelName sortName binName letName projName constName litName strName s.
Proof.
 unfold exprNodeBody,exprNodeDispatch;cbn[step evalC evalE evalCmp bind].
 destruct(eqb(locals s 0)(W 8));cbn[bind];[apply terminal_bind,expr_node_bvar_terminal|].
 destruct(eqb(locals s 0)(W 9));cbn[bind];[apply terminal_bind,expr_node_sort_terminal|].
 destruct(eqb(locals s 0)(W 10));cbn[bind orb];[apply terminal_bind,expr_node_return_terminal|].
 destruct(eqb(locals s 0)(W 11));cbn[bind orb];[apply terminal_bind,expr_node_return_terminal|].
 destruct(eqb(locals s 0)(W 12));cbn[bind orb];[apply terminal_bind,expr_node_return_terminal|].
 destruct(eqb(locals s 0)(W 13));cbn[bind];[apply terminal_bind,expr_node_return_terminal|].
 destruct(eqb(locals s 0)(W 14));cbn[bind];[apply terminal_bind,expr_node_return_terminal|].
 destruct(eqb(locals s 0)(W 15));cbn[bind];[apply terminal_bind,expr_node_return_terminal|].
 destruct(eqb(locals s 0)(W 16));cbn[bind];[apply terminal_bind,expr_node_return_terminal|].
 destruct(eqb(locals s 0)(W 17));cbn[bind];[apply terminal_bind,expr_node_return_terminal|reflexivity].
Qed.
End AguaLFrontExprNodeDispatch.
Print Assumptions AguaLFrontExprNodeDispatch.expr_node_dispatch.
