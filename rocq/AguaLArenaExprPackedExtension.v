(** Finite packed-row extensions preserve all previous expression handles. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaExprGraph AguaLArenaExprBvarExtension AguaLArenaExprPackedUpdate.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaExprGraph AguaLArenaExprBvarExtension AguaLArenaExprPackedUpdate.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprPackedExtension.
Local Opaque U W.
Lemma packed_narrow_extend k rows updated g i node:
 NodesExtend(word*word)(handle ExprKind)word(packedExprRows k rows)updated->
 exprNarrowNodeAt rows g i=Some node->exprNarrowNodeAt(exprWithPacked k rows updated)g i=Some node.
Proof.
 intros Ext View;destruct k.
 - exact View.
 - unfold exprNarrowNodeAt in *;cbn[exprWithPacked bvarRows fvarRows sortRows constRows lamRows forallRows letRows litRows projRows].
   destruct(g=?0);[exact View|];destruct(g=?1);[exact View|];destruct(g=?2);[exact View|];destruct(g=?3);[exact View|].
   destruct(g=?5);[|exact View].
   destruct(nth_error(nodes(lamRows rows))i)as[key|]eqn:Row;[|discriminate].
   rewrite(Ext i key Row);exact View.
 - unfold exprNarrowNodeAt in *;cbn[exprWithPacked bvarRows fvarRows sortRows constRows lamRows forallRows letRows litRows projRows].
   destruct(g=?0);[exact View|];destruct(g=?1);[exact View|];destruct(g=?2);[exact View|];destruct(g=?3);[exact View|];destruct(g=?5);[exact View|].
   destruct(g=?6);[|exact View].
   destruct(nth_error(nodes(forallRows rows))i)as[key|]eqn:Row;[|discriminate].
   rewrite(Ext i key Row);exact View.
Qed.
Lemma packed_wide_extend k rows updated i node:
 NodesExtend(word*word)(handle ExprKind)word(packedExprRows k rows)updated->
 exprWideNodeAt rows i=Some node->exprWideNodeAt(exprWithPacked k rows updated)i=Some node.
Proof.
 intros Ext View;destruct k;try exact View.
 unfold exprWideNodeAt in *;cbn[exprWithPacked appRows].
 destruct(nth_error(nodes(appRows rows))i)as[key|]eqn:Row;[|discriminate].
 rewrite(Ext i key Row);exact View.
Qed.
Theorem packed_update_extends k graph persistent scratch:
 NodesExtend(word*word)(handle ExprKind)word(packedExprRows k(persistentExprs graph))persistent->
 NodesExtend(word*word)(handle ExprKind)word(packedExprRows k(scratchExprs graph))scratch->
 ExprViewsExtend graph(exprPackedUpdate k graph persistent scratch).
Proof.
 intros P S h node View;unfold exprView in *;cbn[exprPackedUpdate exprScratchOpen].
 destruct(U h<?hmodulus);[|discriminate].
 destruct((tier(@decode ExprKind h)=?0)||exprScratchOpen graph);[|discriminate].
 unfold exprRowsAt;cbn[exprPackedUpdate persistentExprs scratchExprs].
 unfold exprRowsAt in View;destruct(tier(@decode ExprKind h)=?0);destruct(isWide(@decode ExprKind h)).
 - eapply packed_wide_extend;[exact P|exact View].
 - eapply packed_narrow_extend;[exact P|exact View].
 - eapply packed_wide_extend;[exact S|exact View].
 - eapply packed_narrow_extend;[exact S|exact View].
Qed.
End AguaLArenaExprPackedExtension.
Print Assumptions AguaLArenaExprPackedExtension.packed_update_extends.
