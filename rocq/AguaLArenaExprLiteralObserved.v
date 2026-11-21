(** Projected literal rows and the actual constructor footprint establish all
    ten expression observations, retaining every other physical record. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaProtectedPool AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaConstructorReadFrame AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawProjection AguaLArenaLiteralRawObserved
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLArenaExprLiteralUpdate.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaProtectedPool AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaConstructorReadFrame AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawProjection AguaLArenaLiteralRawObserved
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLArenaExprLiteralUpdate.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprLiteralObserved.
Lemma literal_other_expr_rows A rows d make m mf t:CLit<>d->U t<2->ConstructorFrame CLit m mf->
 ExprRowsObserved A rows d make m t->ExprRowsObserved A rows d make mf t.
Proof.
 intros Different Tier Frame Before;apply expr_rows_read_frame with(m:=m);[exact Tier| | |exact Before].
 - apply constructor_read_frame with(c:=CLit);[exact Different|exact Frame].
 - intro address;exact(protected_pool_read CLit m mf address Frame).
Qed.
Lemma literal_update_tier rows m mf t raws:U t<2->ConstructorFrame CLit m mf->ExprTierObserved rows m t->
 LiteralRawValid raws->LiteralRawTier mf t raws->ExprTierObserved(exprWithLiterals rows(literalProjectedRows raws))mf t.
Proof.
 intros Tier Frame Before Valid Raw;constructor;cbn[exprWithLiterals bvarRows fvarRows sortRows constRows appRows lamRows forallRows letRows litRows projRows].
 - eapply literal_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_bvars rows m t Before)].
 - eapply literal_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_fvars rows m t Before)].
 - eapply literal_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_sorts rows m t Before)].
 - eapply literal_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_consts rows m t Before)].
 - eapply literal_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_apps rows m t Before)].
 - eapply literal_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lams rows m t Before)].
 - eapply literal_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_foralls rows m t Before)].
 - eapply literal_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lets rows m t Before)].
 - apply literal_raw_rows_observed;assumption.
 - eapply literal_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_projs rows m t Before)].
Qed.
Theorem literal_update_observed graph m mf persistent scratch:
 ExprObserved graph m->ConstructorFrame CLit m mf->
 LiteralRawValid persistent->LiteralRawValid scratch->LiteralRawStore mf(exprScratchOpen graph)persistent scratch->
 ExprObserved(exprLiteralUpdate graph(literalProjectedRows persistent)(literalProjectedRows scratch))mf.
Proof.
 intros[Open[BeforeP BeforeS]]Frame ValidP ValidS[_[AfterOpen[AfterP[AfterS Rest]]]].
 split;[exact AfterOpen|];split;apply literal_update_tier with(m:=m);try assumption;reflexivity.
Qed.
End AguaLArenaExprLiteralObserved.
Print Assumptions AguaLArenaExprLiteralObserved.literal_update_observed.
