(** Physical let/projection stores preserve observations for all ten
    expression constructors under the exact constructor footprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaProtectedObservations AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprProtected
 AguaLArenaTripleExprLayout AguaLArenaExprTripleUpdate.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaProtectedObservations AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprProtected
 AguaLArenaTripleExprLayout AguaLArenaExprTripleUpdate.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprTripleObserved.
Local Opaque U W.
Lemma triple_expr_rows k m t rows:TripleTier k m t rows->
 ExprRowsObserved(word*word*word)rows(tripleExprConstructor k)(fun key=>tripleExprNode k(fst(fst key))(snd(fst key))(snd key))m t.
Proof.
 intros[Count[_[_[Fields _]]]];split;[exact Count|].
 intros i key Row;destruct(Fields i key Row)as[A[B C]];unfold tripleFirst,tripleSecond,tripleThird in A,B,C;destruct k;
 cbn[exprRecordFields tripleExprConstructor tripleExprNode tripleFirst tripleSecond tripleThird]in *;
 rewrite A,B,C;reflexivity.
Qed.
Lemma triple_update_tier k rows m mf t updated:U t<2->ConstructorFrame(tripleExprConstructor k)m mf->
 ExprTierObserved rows m t->TripleTier k mf t updated->ExprTierObserved(exprWithTriple k rows updated)mf t.
Proof.
 intros Tier Frame Before Updated;destruct k;constructor;
 cbn[exprWithTriple bvarRows fvarRows sortRows constRows appRows lamRows forallRows letRows litRows projRows].
 - eapply protected_expr_rows with(c:=CLet)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_bvars rows m t Before)].
 - eapply protected_expr_rows with(c:=CLet)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_fvars rows m t Before)].
 - eapply protected_expr_rows with(c:=CLet)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_sorts rows m t Before)].
 - eapply protected_expr_rows with(c:=CLet)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_consts rows m t Before)].
 - eapply protected_expr_rows with(c:=CLet)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_apps rows m t Before)].
 - eapply protected_expr_rows with(c:=CLet)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lams rows m t Before)].
 - eapply protected_expr_rows with(c:=CLet)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_foralls rows m t Before)].
 - exact(triple_expr_rows TLet mf t updated Updated).
 - eapply protected_expr_rows with(c:=CLet)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lits rows m t Before)].
 - eapply protected_expr_rows with(c:=CLet)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_projs rows m t Before)].
 - eapply protected_expr_rows with(c:=CProj)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_bvars rows m t Before)].
 - eapply protected_expr_rows with(c:=CProj)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_fvars rows m t Before)].
 - eapply protected_expr_rows with(c:=CProj)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_sorts rows m t Before)].
 - eapply protected_expr_rows with(c:=CProj)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_consts rows m t Before)].
 - eapply protected_expr_rows with(c:=CProj)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_apps rows m t Before)].
 - eapply protected_expr_rows with(c:=CProj)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lams rows m t Before)].
 - eapply protected_expr_rows with(c:=CProj)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_foralls rows m t Before)].
 - eapply protected_expr_rows with(c:=CProj)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lets rows m t Before)].
 - eapply protected_expr_rows with(c:=CProj)(m:=m);[discriminate|exact Tier|exact Frame|exact(expr_lits rows m t Before)].
 - exact(triple_expr_rows TProj mf t updated Updated).
Qed.
Theorem triple_update_observed k graph m mf persistent scratch:
 ExprObserved graph m->ConstructorFrame(tripleExprConstructor k)m mf->
 TripleStore k mf(exprScratchOpen graph)persistent scratch->ExprObserved(exprTripleUpdate k graph persistent scratch)mf.
Proof.
 intros[Open[BeforeP BeforeS]]Frame[_[AfterOpen[AfterP[AfterS Rest]]]].
 split;[exact AfterOpen|];split;apply triple_update_tier with(m:=m);try assumption;reflexivity.
Qed.
End AguaLArenaExprTripleObserved.
Print Assumptions AguaLArenaExprTripleObserved.triple_update_observed.
