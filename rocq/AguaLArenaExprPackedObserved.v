(** Packed application/lambda/forall stores and their real constructor frames
    preserve all ten physical expression observations. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash AguaLArenaProtectedObservations
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprProtected AguaLArenaExprPackedUpdate.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash AguaLArenaProtectedObservations
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprProtected AguaLArenaExprPackedUpdate.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprPackedObserved.
Local Opaque U W.
Lemma packed_expr_rows k m t rows:
 PairTier word ExprKind(constructorSchema(packedExprConstructor k))
 (packedFieldLow(constructorSchema(packedExprConstructor k)))(packedFieldHigh(constructorSchema(packedExprConstructor k)))fnvPair m t rows->
 ExprRowsObserved(word*word)rows(packedExprConstructor k)(fun key=>packedExprNode k(fst key)(snd key))m t.
Proof.
 intros[Count[_[_[Fields _]]]];split;[exact Count|].
 intros i key Row;destruct(Fields i key Row)as[Low High];destruct k;
 cbn[exprRecordFields packedExprConstructor packedExprNode]in *;rewrite Low,High;reflexivity.
Qed.
Lemma packed_update_tier k rows m mf t updated:U t<2->ConstructorFrame(packedExprConstructor k)m mf->ExprTierObserved rows m t->
 PairTier word ExprKind(constructorSchema(packedExprConstructor k))
 (packedFieldLow(constructorSchema(packedExprConstructor k)))(packedFieldHigh(constructorSchema(packedExprConstructor k)))fnvPair mf t updated->
 ExprTierObserved(exprWithPacked k rows updated)mf t.
Proof.
 intros Tier Frame Before Updated;destruct k;constructor;
 cbn[exprWithPacked bvarRows fvarRows sortRows constRows appRows lamRows forallRows letRows litRows projRows].
 - eapply protected_expr_rows with(c:=CApp)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_bvars rows m t Before)].
 - eapply protected_expr_rows with(c:=CApp)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_fvars rows m t Before)].
 - eapply protected_expr_rows with(c:=CApp)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_sorts rows m t Before)].
 - eapply protected_expr_rows with(c:=CApp)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_consts rows m t Before)].
 - exact(packed_expr_rows PApp mf t updated Updated).
 - eapply protected_expr_rows with(c:=CApp)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lams rows m t Before)].
 - eapply protected_expr_rows with(c:=CApp)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_foralls rows m t Before)].
 - eapply protected_expr_rows with(c:=CApp)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lets rows m t Before)].
 - eapply protected_expr_rows with(c:=CApp)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lits rows m t Before)].
 - eapply protected_expr_rows with(c:=CApp)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_projs rows m t Before)].
 - eapply protected_expr_rows with(c:=CLam)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_bvars rows m t Before)].
 - eapply protected_expr_rows with(c:=CLam)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_fvars rows m t Before)].
 - eapply protected_expr_rows with(c:=CLam)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_sorts rows m t Before)].
 - eapply protected_expr_rows with(c:=CLam)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_consts rows m t Before)].
 - eapply protected_expr_rows with(c:=CLam)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_apps rows m t Before)].
 - exact(packed_expr_rows PLam mf t updated Updated).
 - eapply protected_expr_rows with(c:=CLam)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_foralls rows m t Before)].
 - eapply protected_expr_rows with(c:=CLam)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lets rows m t Before)].
 - eapply protected_expr_rows with(c:=CLam)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lits rows m t Before)].
 - eapply protected_expr_rows with(c:=CLam)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_projs rows m t Before)].
 - eapply protected_expr_rows with(c:=CForall)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_bvars rows m t Before)].
 - eapply protected_expr_rows with(c:=CForall)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_fvars rows m t Before)].
 - eapply protected_expr_rows with(c:=CForall)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_sorts rows m t Before)].
 - eapply protected_expr_rows with(c:=CForall)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_consts rows m t Before)].
 - eapply protected_expr_rows with(c:=CForall)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_apps rows m t Before)].
 - eapply protected_expr_rows with(c:=CForall)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lams rows m t Before)].
 - exact(packed_expr_rows PForall mf t updated Updated).
 - eapply protected_expr_rows with(c:=CForall)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lets rows m t Before)].
 - eapply protected_expr_rows with(c:=CForall)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lits rows m t Before)].
 - eapply protected_expr_rows with(c:=CForall)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_projs rows m t Before)].
Qed.
Theorem packed_update_observed k graph m mf persistent scratch:
 ExprObserved graph m->ConstructorFrame(packedExprConstructor k)m mf->
 PairStore word ExprKind(constructorSchema(packedExprConstructor k))
 (packedFieldLow(constructorSchema(packedExprConstructor k)))(packedFieldHigh(constructorSchema(packedExprConstructor k)))fnvPair
 mf(exprScratchOpen graph)persistent scratch->ExprObserved(exprPackedUpdate k graph persistent scratch)mf.
Proof.
 intros[Open[BeforeP BeforeS]]Frame[_[AfterOpen[AfterP[AfterS Rest]]]].
 split;[exact AfterOpen|];split;apply packed_update_tier with(m:=m);try assumption;reflexivity.
Qed.
End AguaLArenaExprPackedObserved.
Print Assumptions AguaLArenaExprPackedObserved.packed_update_observed.
