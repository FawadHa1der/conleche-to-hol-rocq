(** Concrete row and handle readback equals the finite expression graph
    in both success and failure cases, including the wide application path. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields AguaLArenaSchema
 AguaLArenaSchemas AguaLArenaTable AguaLArenaLevelPhysical AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields AguaLArenaSchema
 AguaLArenaSchemas AguaLArenaTable AguaLArenaLevelPhysical AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprPhysicalReadback.
Local Opaque U W.
Theorem expr_row_readback A rows c make m t i:ExprRowsObserved A rows c make m t->
 physicalExprRecord c m t i=option_map make(nth_error(nodes rows)(Z.to_nat(U i))).
Proof.
 intros[Count Fields];unfold physicalExprRecord.
 destruct(nth_error(nodes rows)(Z.to_nat(U i)))as[key|]eqn:Row;cbn[option_map].
 - assert(Inside:(Z.to_nat(U i)<List.length(nodes rows))%nat)by(apply nth_error_Some;rewrite Row;discriminate).
   assert(Bound:(U i<?U(count(constructorSchema c)m t))=true).
   { apply Z.ltb_lt;rewrite Count;pose proof(U_range i);lia. }
   rewrite Bound;apply Fields;exact Row.
 - apply nth_error_None in Row.
   assert(Bound:(U i<?U(count(constructorSchema c)m t))=false).
   { apply Z.ltb_ge;rewrite Count;pose proof(U_range i);lia. }
   now rewrite Bound.
Qed.
Theorem expr_narrow_readback rows m t g i:ExprTierObserved rows m t->
 physicalExprNarrow m t g i=exprNarrowNodeAt rows g(Z.to_nat(U i)).
Proof.
 intro Obs;unfold physicalExprNarrow,exprNarrowNodeAt.
 destruct(g=?0);[apply expr_row_readback;exact(expr_bvars rows m t Obs)|].
 destruct(g=?1);[apply expr_row_readback;exact(expr_fvars rows m t Obs)|].
 destruct(g=?2);[apply expr_row_readback;exact(expr_sorts rows m t Obs)|].
 destruct(g=?3);[apply expr_row_readback;exact(expr_consts rows m t Obs)|].
 destruct(g=?5);[apply expr_row_readback;exact(expr_lams rows m t Obs)|].
 destruct(g=?6);[apply expr_row_readback;exact(expr_foralls rows m t Obs)|].
 destruct(g=?7);[apply expr_row_readback;exact(expr_lets rows m t Obs)|].
 destruct(g=?8);[apply expr_row_readback;exact(expr_lits rows m t Obs)|].
 destruct(g=?9);[apply expr_row_readback;exact(expr_projs rows m t Obs)|reflexivity].
Qed.
Theorem expr_wide_readback rows m t i:ExprTierObserved rows m t->
 physicalExprRecord CApp m t i=exprWideNodeAt rows(Z.to_nat(U i)).
Proof. intro Obs;apply expr_row_readback;exact(expr_apps rows m t Obs). Qed.
Theorem observed_expr_tier graph m t:ExprObserved graph m->U t<2->ExprTierObserved(exprRowsAt graph(U t))m t.
Proof. intros[_[P S]]T;destruct(tier_word_cases t T)as[E|E];subst t;[exact P|exact S]. Qed.
Theorem expr_view_readback graph m h:ExprObserved graph m->physicalExprView m h=exprView graph h.
Proof.
 intro Obs;unfold physicalExprView,exprView;rewrite(proj1 Obs).
 destruct(U h<?hmodulus);[|reflexivity].
 destruct((tier(@decode ExprKind h)=?0)||exprScratchOpen graph);[|reflexivity].
 pose proof(handle_tier_bound ExprKind(decode h))as T.
 pose proof(handle_index_bound ExprKind(decode h))as I.
 assert(TW:U(W(tier(@decode ExprKind h)))=tier(@decode ExprKind h)).
 { rewrite U_W;apply Z.mod_small;unfold wordModulus;lia. }
 assert(IW:U(W(index(@decode ExprKind h)))=index(@decode ExprKind h)).
 { rewrite U_W;apply Z.mod_small;destruct(isWide(@decode ExprKind h))in I;unfold wordModulus;lia. }
 pose proof(observed_expr_tier graph m(W(tier(@decode ExprKind h)))Obs ltac:(rewrite TW;lia))as Rows.
 rewrite TW in Rows;destruct(isWide(@decode ExprKind h)).
 - rewrite(expr_wide_readback _ _ _ _ Rows),IW;reflexivity.
 - rewrite(expr_narrow_readback _ _ _ _ _ Rows),IW;reflexivity.
Qed.
End AguaLArenaExprPhysicalReadback.
Print Assumptions AguaLArenaExprPhysicalReadback.expr_view_readback.
