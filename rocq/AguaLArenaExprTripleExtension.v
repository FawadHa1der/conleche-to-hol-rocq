(** Appending let/projection rows preserves every previously defined handle. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaExprGraph AguaLArenaExprBvarExtension AguaLArenaTripleExprLayout AguaLArenaExprTripleUpdate.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaExprGraph AguaLArenaExprBvarExtension AguaLArenaTripleExprLayout AguaLArenaExprTripleUpdate.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprTripleExtension.
Local Opaque U W.
Lemma triple_narrow_extend k rows updated g i node:
 NodesExtend(word*word*word)(handle ExprKind)word(tripleExprRows k rows)updated->
 exprNarrowNodeAt rows g i=Some node->exprNarrowNodeAt(exprWithTriple k rows updated)g i=Some node.
Proof.
 intros Ext View;destruct k;
 unfold exprNarrowNodeAt in *;cbn[exprWithTriple bvarRows fvarRows sortRows constRows lamRows forallRows letRows litRows projRows];
 destruct(g=?0);try exact View;destruct(g=?1);try exact View;destruct(g=?2);try exact View;
 destruct(g=?3);try exact View;destruct(g=?5);try exact View;destruct(g=?6);try exact View.
 - destruct(g=?7);[|exact View].
   destruct(nth_error(nodes(letRows rows))i)as[key|]eqn:Row;[|discriminate].
   rewrite(Ext i key Row);exact View.
 - destruct(g=?7);[exact View|];destruct(g=?8);[exact View|];destruct(g=?9);[|exact View].
   destruct(nth_error(nodes(projRows rows))i)as[key|]eqn:Row;[|discriminate].
   rewrite(Ext i key Row);exact View.
Qed.
Theorem triple_update_extends k graph persistent scratch:
 NodesExtend(word*word*word)(handle ExprKind)word(tripleExprRows k(persistentExprs graph))persistent->
 NodesExtend(word*word*word)(handle ExprKind)word(tripleExprRows k(scratchExprs graph))scratch->
 ExprViewsExtend graph(exprTripleUpdate k graph persistent scratch).
Proof.
 intros P S h node View;unfold exprView in *;cbn[exprTripleUpdate exprScratchOpen].
 destruct(U h<?hmodulus);[|discriminate].
 destruct((tier(@decode ExprKind h)=?0)||exprScratchOpen graph);[|discriminate].
 unfold exprRowsAt;cbn[exprTripleUpdate persistentExprs scratchExprs].
 unfold exprRowsAt in View;destruct(tier(@decode ExprKind h)=?0);destruct(isWide(@decode ExprKind h)).
 - destruct k;exact View.
 - eapply triple_narrow_extend;[exact P|exact View].
 - destruct k;exact View.
 - eapply triple_narrow_extend;[exact S|exact View].
Qed.
End AguaLArenaExprTripleExtension.
Print Assumptions AguaLArenaExprTripleExtension.triple_update_extends.
