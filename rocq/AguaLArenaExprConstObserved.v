(** Actual constant rows and their metadata-column footprint establish all ten
    expression observations, preserving every other physical record. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLArenaExprConstUpdate.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLArenaExprConstUpdate.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprConstObserved.
Lemma const_packed_rows m t rows:PairTier word ExprKind(constructorSchema CConst)(packedFieldLow(constructorSchema CConst))(packedFieldHigh(constructorSchema CConst))fnvPair m t rows->
 ExprRowsObserved(word*word)rows CConst(fun key=>NodeConst(fst key)(snd key)) m t.
Proof.
 intros[Count[_[_[Fields _]]]];split;[exact Count|];intros i key Row;destruct(Fields i key Row)as[Low High];cbn[exprRecordFields];rewrite Low,High;reflexivity.
Qed.
Lemma const_other_expr_rows A rows d make m mf t:CConst<>d->U t<2->ExtraConstructorFrame CConst 60 m mf->
 ExprRowsObserved A rows d make m t->ExprRowsObserved A rows d make mf t.
Proof.
 intros Different Tier Frame Before;apply expr_rows_read_frame with(m:=m);[exact Tier| | |exact Before].
 - apply extra_store_read_frame with(c:=CConst)(col:=60%nat);[exact Different|destruct d;discriminate|destruct d;discriminate|exact Frame].
 - apply extra_pool_read with(c:=CConst)(col:=60%nat);[discriminate|exact Frame].
Qed.
Lemma const_update_tier rows m mf t consts:U t<2->ExtraConstructorFrame CConst 60 m mf->ExprTierObserved rows m t->
 PairTier word ExprKind(constructorSchema CConst)(packedFieldLow(constructorSchema CConst))(packedFieldHigh(constructorSchema CConst))fnvPair mf t consts->ExprTierObserved(exprWithConsts rows consts)mf t.
Proof.
 intros Tier Frame Before Consts;constructor;cbn[exprWithConsts bvarRows fvarRows sortRows constRows appRows lamRows forallRows letRows litRows projRows].
 - eapply const_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_bvars rows m t Before)].
 - eapply const_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_fvars rows m t Before)].
 - eapply const_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_sorts rows m t Before)].
 - apply const_packed_rows;exact Consts.
 - eapply const_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_apps rows m t Before)].
 - eapply const_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lams rows m t Before)].
 - eapply const_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_foralls rows m t Before)].
 - eapply const_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lets rows m t Before)].
 - eapply const_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lits rows m t Before)].
 - eapply const_other_expr_rows with(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_projs rows m t Before)].
Qed.
Theorem const_update_observed graph m mf persistent scratch:
 ExprObserved graph m->ExtraConstructorFrame CConst 60 m mf->
 PairStore word ExprKind(constructorSchema CConst)(packedFieldLow(constructorSchema CConst))(packedFieldHigh(constructorSchema CConst))fnvPair mf(exprScratchOpen graph)persistent scratch->
 ExprObserved(exprConstUpdate graph persistent scratch)mf.
Proof.
 intros[Open[BeforeP BeforeS]]Frame[_[AfterOpen[AfterP[AfterS Rest]]]].
 split;[exact AfterOpen|];split;apply const_update_tier with(m:=m);try assumption;reflexivity.
Qed.
End AguaLArenaExprConstObserved.
Print Assumptions AguaLArenaExprConstObserved.const_update_observed.
