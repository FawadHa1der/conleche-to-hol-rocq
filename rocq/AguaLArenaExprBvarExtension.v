(** Replacing bvar tables by finite row extensions preserves every old
    expression view, including wide applications and all other constructors. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaExprGraph AguaLArenaExprBvarUpdate.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension AguaLArenaExprGraph AguaLArenaExprBvarUpdate.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprBvarExtension.
Local Opaque U W.
Definition ExprViewsExtend before after:=forall h node,exprView before h=Some node->exprView after h=Some node.
Lemma bvar_narrow_extend rows bvars g i node:
 NodesExtend word(handle ExprKind)word(bvarRows rows)bvars->
 exprNarrowNodeAt rows g i=Some node->exprNarrowNodeAt(exprWithBvars rows bvars)g i=Some node.
Proof.
 intros Ext View;unfold exprNarrowNodeAt in *;
 cbn[exprWithBvars bvarRows fvarRows sortRows constRows lamRows forallRows letRows litRows projRows].
 destruct(g=?0);[|exact View].
 destruct(nth_error(nodes(bvarRows rows))i)as[key|]eqn:Row;[|discriminate].
 rewrite(Ext i key Row);exact View.
Qed.
Theorem bvar_update_extends graph persistent scratch:
 NodesExtend word(handle ExprKind)word(bvarRows(persistentExprs graph))persistent->
 NodesExtend word(handle ExprKind)word(bvarRows(scratchExprs graph))scratch->
 ExprViewsExtend graph(exprBvarUpdate graph persistent scratch).
Proof.
 intros P S h node View;unfold exprView in *;cbn[exprBvarUpdate exprScratchOpen].
 destruct(U h<?hmodulus);[|discriminate].
 destruct((tier(@decode ExprKind h)=?0)||exprScratchOpen graph);[|discriminate].
 unfold exprRowsAt;cbn[exprBvarUpdate persistentExprs scratchExprs].
 unfold exprRowsAt in View;destruct(tier(@decode ExprKind h)=?0);destruct(isWide(@decode ExprKind h)).
 - exact View.
 - eapply bvar_narrow_extend;[exact P|exact View].
 - exact View.
 - eapply bvar_narrow_extend;[exact S|exact View].
Qed.
End AguaLArenaExprBvarExtension.
Print Assumptions AguaLArenaExprBvarExtension.bvar_update_extends.
