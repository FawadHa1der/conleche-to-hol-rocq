(** The actual bvar constructor footprint and resulting word store establish
    the complete ten-constructor physical expression observation afterward. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaWordFind AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaProtectedObservations
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprProtected AguaLArenaExprBvarUpdate.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaWordFind AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaProtectedObservations
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprProtected AguaLArenaExprBvarUpdate.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprBvarObserved.
Lemma bvar_word_rows m t rows:WordTier word ExprKind(constructorSchema CBVar)fnvWord m t rows->
 ExprRowsObserved word rows CBVar NodeBvar m t.
Proof.
 intros[Count[_[_[Fields _]]]];split;[exact Count|].
 intros i key Row;cbn[exprRecordFields];rewrite(Fields i key Row);reflexivity.
Qed.
Lemma bvar_update_tier rows m mf t bvars:U t<2->ConstructorFrame CBVar m mf->ExprTierObserved rows m t->
 WordTier word ExprKind(constructorSchema CBVar)fnvWord mf t bvars->ExprTierObserved(exprWithBvars rows bvars)mf t.
Proof.
 intros Tier Frame Before Bvars;constructor;cbn[exprWithBvars bvarRows fvarRows sortRows constRows appRows lamRows forallRows letRows litRows projRows].
 - apply bvar_word_rows;exact Bvars.
 - eapply protected_expr_rows with(c:=CBVar)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_fvars rows m t Before)].
 - eapply protected_expr_rows with(c:=CBVar)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_sorts rows m t Before)].
 - eapply protected_expr_rows with(c:=CBVar)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_consts rows m t Before)].
 - eapply protected_expr_rows with(c:=CBVar)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_apps rows m t Before)].
 - eapply protected_expr_rows with(c:=CBVar)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lams rows m t Before)].
 - eapply protected_expr_rows with(c:=CBVar)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_foralls rows m t Before)].
 - eapply protected_expr_rows with(c:=CBVar)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lets rows m t Before)].
 - eapply protected_expr_rows with(c:=CBVar)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lits rows m t Before)].
 - eapply protected_expr_rows with(c:=CBVar)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_projs rows m t Before)].
Qed.
Theorem bvar_update_observed graph m mf persistent scratch:
 ExprObserved graph m->ConstructorFrame CBVar m mf->
 WordStore word ExprKind(constructorSchema CBVar)fnvWord mf(exprScratchOpen graph)persistent scratch->
 ExprObserved(exprBvarUpdate graph persistent scratch)mf.
Proof.
 intros[Open[BeforeP BeforeS]]Frame[_[AfterOpen[AfterP[AfterS Rest]]]].
 split;[exact AfterOpen|];split;apply bvar_update_tier with(m:=m);try assumption;reflexivity.
Qed.
End AguaLArenaExprBvarObserved.
Print Assumptions AguaLArenaExprBvarObserved.bvar_update_observed.
