(** Actual sort rows and their metadata-column footprint establish all ten
    expression observations, preserving every other physical record. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaWordFind AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLArenaExprSortUpdate.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaWordFind AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLArenaExprSortUpdate.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprSortObserved.
Lemma sort_word_rows m t rows:WordTier word ExprKind(constructorSchema CSort)fnvWord m t rows->
 ExprRowsObserved word rows CSort NodeSort m t.
Proof.
 intros[Count[_[_[Fields _]]]];split;[exact Count|];intros i key Row;cbn[exprRecordFields];rewrite(Fields i key Row);reflexivity.
Qed.
Lemma sort_other_expr_rows A rows d make m mf t:CSort<>d->U t<2->ExtraConstructorFrame CSort 59 m mf->
 ExprRowsObserved A rows d make m t->ExprRowsObserved A rows d make mf t.
Proof.
 intros Different Tier Frame Before;apply expr_rows_read_frame with(m:=m);[exact Tier| | |exact Before].
 - apply extra_store_read_frame with(c:=CSort)(col:=59%nat);[exact Different|destruct d;discriminate|destruct d;discriminate|exact Frame].
 - apply extra_pool_read with(c:=CSort)(col:=59%nat);[discriminate|exact Frame].
Qed.
Lemma sort_update_tier rows m mf t sorts:U t<2->ExtraConstructorFrame CSort 59 m mf->ExprTierObserved rows m t->
 WordTier word ExprKind(constructorSchema CSort)fnvWord mf t sorts->ExprTierObserved(exprWithSorts rows sorts)mf t.
Proof.
 intros Tier Frame Before Sorts;constructor;cbn[exprWithSorts bvarRows fvarRows sortRows constRows appRows lamRows forallRows letRows litRows projRows].
 - eapply sort_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_bvars rows m t Before)].
 - eapply sort_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_fvars rows m t Before)].
 - apply sort_word_rows;exact Sorts.
 - eapply sort_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_consts rows m t Before)].
 - eapply sort_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_apps rows m t Before)].
 - eapply sort_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lams rows m t Before)].
 - eapply sort_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_foralls rows m t Before)].
 - eapply sort_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lets rows m t Before)].
 - eapply sort_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lits rows m t Before)].
 - eapply sort_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_projs rows m t Before)].
Qed.
Theorem sort_update_observed graph m mf persistent scratch:
 ExprObserved graph m->ExtraConstructorFrame CSort 59 m mf->
 WordStore word ExprKind(constructorSchema CSort)fnvWord mf(exprScratchOpen graph)persistent scratch->
 ExprObserved(exprSortUpdate graph persistent scratch)mf.
Proof.
 intros[Open[BeforeP BeforeS]]Frame[_[AfterOpen[AfterP[AfterS Rest]]]].
 split;[exact AfterOpen|];split;apply sort_update_tier with(m:=m);try assumption;reflexivity.
Qed.
End AguaLArenaExprSortObserved.
Print Assumptions AguaLArenaExprSortObserved.sort_update_observed.
