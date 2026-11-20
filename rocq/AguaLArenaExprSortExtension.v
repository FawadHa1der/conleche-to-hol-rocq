(** Replacing sort tables by finite row extensions preserves every old
    expression view, including wide applications and all other constructors. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaExprGraph AguaLArenaExprSortUpdate AguaLArenaExprBvarExtension.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension AguaLArenaExprGraph AguaLArenaExprSortUpdate AguaLArenaExprBvarExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprSortExtension.
Local Opaque U W.
Lemma sort_narrow_extend rows sorts g i node:
 NodesExtend word(handle ExprKind)word(sortRows rows)sorts->
 exprNarrowNodeAt rows g i=Some node->exprNarrowNodeAt(exprWithSorts rows sorts)g i=Some node.
Proof.
 intros Ext View;unfold exprNarrowNodeAt in *;
 cbn[exprWithSorts bvarRows fvarRows sortRows constRows lamRows forallRows letRows litRows projRows].
 destruct(g=?0);[exact View|];destruct(g=?1);[exact View|];destruct(g=?2);[|exact View].
 destruct(nth_error(nodes(sortRows rows))i)as[key|]eqn:Row;[|discriminate].
 rewrite(Ext i key Row);exact View.
Qed.
Theorem sort_update_extends graph persistent scratch:
 NodesExtend word(handle ExprKind)word(sortRows(persistentExprs graph))persistent->
 NodesExtend word(handle ExprKind)word(sortRows(scratchExprs graph))scratch->
 ExprViewsExtend graph(exprSortUpdate graph persistent scratch).
Proof.
 intros P S h node View;unfold exprView in *;cbn[exprSortUpdate exprScratchOpen].
 destruct(U h<?hmodulus);[|discriminate].
 destruct((tier(@decode ExprKind h)=?0)||exprScratchOpen graph);[|discriminate].
 unfold exprRowsAt;cbn[exprSortUpdate persistentExprs scratchExprs].
 unfold exprRowsAt in View;destruct(tier(@decode ExprKind h)=?0);destruct(isWide(@decode ExprKind h)).
 - exact View.
 - eapply sort_narrow_extend;[exact P|exact View].
 - exact View.
 - eapply sort_narrow_extend;[exact S|exact View].
Qed.
End AguaLArenaExprSortExtension.
Print Assumptions AguaLArenaExprSortExtension.sort_update_extends.
