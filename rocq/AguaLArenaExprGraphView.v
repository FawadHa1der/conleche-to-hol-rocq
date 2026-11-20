(** Canonical finite expression handle views, including the separate wide
    application encoding and rejection of narrow tag four. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaTable AguaLArenaExprGraph.
Import X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaTable AguaLArenaExprGraph.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprGraphView.
Local Opaque U W.
Theorem expr_view_narrow graph g t i:U g<16->U t<2->U i<67108864->
 ((U t=?0)||exprScratchOpen graph)=true->
 exprView graph(narrowWord g t i)=exprNarrowNodeAt(exprRowsAt graph(U t))(U g)(Z.to_nat(U i)).
Proof.
 intros G T I Open;unfold exprView;rewrite(proj2(Z.ltb_lt _ _)(narrow_word_fit g t i G T I)).
 destruct(decoded_narrow_fields ExprKind g t i G T I)as[Wide[Tag[Tier Index]]].
 rewrite Wide,Tag,Tier,Index,Open;reflexivity.
Qed.
Theorem expr_view_wide graph t i:U t<2->U i<1073741824->
 ((U t=?0)||exprScratchOpen graph)=true->
 exprView graph(wideWord t i)=exprWideNodeAt(exprRowsAt graph(U t))(Z.to_nat(U i)).
Proof.
 intros T I Open;unfold exprView;rewrite(proj2(Z.ltb_lt _ _)(wide_word_fit t i T I)).
 destruct(decoded_wide_fields ExprKind t i T I)as[Wide[Tag[Tier Index]]].
 rewrite Wide,Tier,Index,Open;reflexivity.
Qed.
Theorem expr_view_fit graph h node:exprView graph h=Some node->U h<hmodulus.
Proof. unfold exprView;destruct(U h<?hmodulus)eqn:F;[intros;now apply Z.ltb_lt|discriminate]. Qed.
Lemma empty_expr_narrow g i:exprNarrowNodeAt emptyExprTables g i=None.
Proof.
 unfold exprNarrowNodeAt;cbn[emptyExprTables bvarRows fvarRows sortRows constRows lamRows forallRows letRows litRows projRows empty nodes].
 rewrite !nth_error_nil;repeat destruct(g=?_);reflexivity.
Qed.
Lemma empty_expr_wide i:exprWideNodeAt emptyExprTables i=None.
Proof. unfold exprWideNodeAt;cbn[emptyExprTables appRows empty nodes];now rewrite nth_error_nil. Qed.
Theorem empty_expr_view h:exprView emptyExprGraph h=None.
Proof.
 unfold exprView;destruct(U h<?hmodulus);[|reflexivity].
 destruct((tier(@decode ExprKind h)=?0)||exprScratchOpen emptyExprGraph);[|reflexivity].
 unfold exprRowsAt;destruct(tier(@decode ExprKind h)=?0);destruct(isWide(@decode ExprKind h));
 first[apply empty_expr_wide|apply empty_expr_narrow].
Qed.
End AguaLArenaExprGraphView.
Print Assumptions AguaLArenaExprGraphView.expr_view_wide.
Print Assumptions AguaLArenaExprGraphView.empty_expr_view.
