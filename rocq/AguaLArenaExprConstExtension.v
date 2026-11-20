(** Replacing constant tables by finite row extensions preserves every old
    expression view, including wide applications and all other constructors. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaExprGraph AguaLArenaExprConstUpdate AguaLArenaExprBvarExtension.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension AguaLArenaExprGraph AguaLArenaExprConstUpdate AguaLArenaExprBvarExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprConstExtension.
Local Opaque U W.
Lemma const_narrow_extend rows consts g i node:
 NodesExtend(word*word)(handle ExprKind)word(constRows rows)consts->
 exprNarrowNodeAt rows g i=Some node->exprNarrowNodeAt(exprWithConsts rows consts)g i=Some node.
Proof.
 intros Ext View;unfold exprNarrowNodeAt in *;
 cbn[exprWithConsts bvarRows fvarRows sortRows constRows lamRows forallRows letRows litRows projRows].
 destruct(g=?0);[exact View|];destruct(g=?1);[exact View|];destruct(g=?2);[exact View|];destruct(g=?3);[|exact View].
 destruct(nth_error(nodes(constRows rows))i)as[key|]eqn:Row;[|discriminate].
 rewrite(Ext i key Row);exact View.
Qed.
Theorem const_update_extends graph persistent scratch:
 NodesExtend(word*word)(handle ExprKind)word(constRows(persistentExprs graph))persistent->
 NodesExtend(word*word)(handle ExprKind)word(constRows(scratchExprs graph))scratch->
 ExprViewsExtend graph(exprConstUpdate graph persistent scratch).
Proof.
 intros P S h node View;unfold exprView in *;cbn[exprConstUpdate exprScratchOpen].
 destruct(U h<?hmodulus);[|discriminate].
 destruct((tier(@decode ExprKind h)=?0)||exprScratchOpen graph);[|discriminate].
 unfold exprRowsAt;cbn[exprConstUpdate persistentExprs scratchExprs].
 unfold exprRowsAt in View;destruct(tier(@decode ExprKind h)=?0);destruct(isWide(@decode ExprKind h)).
 - exact View.
 - eapply const_narrow_extend;[exact P|exact View].
 - exact View.
 - eapply const_narrow_extend;[exact S|exact View].
Qed.
End AguaLArenaExprConstExtension.
Print Assumptions AguaLArenaExprConstExtension.const_update_extends.
