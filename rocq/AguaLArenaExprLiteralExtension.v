(** Replacing literal tables by finite row extensions preserves every old
    expression view, including wide applications and all other constructors. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaExprGraph AguaLArenaExprLiteralUpdate AguaLArenaExprBvarExtension.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension AguaLArenaExprGraph AguaLArenaExprLiteralUpdate AguaLArenaExprBvarExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprLiteralExtension.
Local Opaque U W.
Lemma literal_narrow_extend rows lits g i node:
 NodesExtend exprLiteral(handle ExprKind)word(litRows rows)lits->
 exprNarrowNodeAt rows g i=Some node->exprNarrowNodeAt(exprWithLiterals rows lits)g i=Some node.
Proof.
 intros Ext View;unfold exprNarrowNodeAt in *;
 cbn[exprWithLiterals bvarRows fvarRows sortRows constRows lamRows forallRows letRows litRows projRows].
 destruct(g=?0);[exact View|];destruct(g=?1);[exact View|];destruct(g=?2);[exact View|];destruct(g=?3);[exact View|];destruct(g=?5);[exact View|];destruct(g=?6);[exact View|];destruct(g=?7);[exact View|];destruct(g=?8);[|exact View].
 destruct(nth_error(nodes(litRows rows))i)as[key|]eqn:Row;[|discriminate].
 rewrite(Ext i key Row);exact View.
Qed.
Theorem literal_update_extends graph persistent scratch:
 NodesExtend exprLiteral(handle ExprKind)word(litRows(persistentExprs graph))persistent->
 NodesExtend exprLiteral(handle ExprKind)word(litRows(scratchExprs graph))scratch->
 ExprViewsExtend graph(exprLiteralUpdate graph persistent scratch).
Proof.
 intros P S h node View;unfold exprView in *;cbn[exprLiteralUpdate exprScratchOpen].
 destruct(U h<?hmodulus);[|discriminate].
 destruct((tier(@decode ExprKind h)=?0)||exprScratchOpen graph);[|discriminate].
 unfold exprRowsAt;cbn[exprLiteralUpdate persistentExprs scratchExprs].
 unfold exprRowsAt in View;destruct(tier(@decode ExprKind h)=?0);destruct(isWide(@decode ExprKind h)).
 - exact View.
 - eapply literal_narrow_extend;[exact P|exact View].
 - exact View.
 - eapply literal_narrow_extend;[exact S|exact View].
Qed.
End AguaLArenaExprLiteralExtension.
Print Assumptions AguaLArenaExprLiteralExtension.literal_update_extends.
