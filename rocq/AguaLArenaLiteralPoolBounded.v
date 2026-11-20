(** Live literal records retain allocated pool slices. Empty initialization
    and writes to other constructors establish this physical invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
 AguaLArenaPool AguaLArenaInitialStorage AguaLArenaInitialExprs AguaLArenaExprGraph AguaLArenaExprObservation
 AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
 AguaLArenaPool AguaLArenaInitialStorage AguaLArenaInitialExprs AguaLArenaExprGraph AguaLArenaExprObservation
 AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralPoolBounded.
Definition LiteralPoolBounded m:=forall t i,U t<2->U i<U(count(constructorSchema CLit)m t)->
 U(field(constructorSchema CLit)m t i(W 1))+U(field(constructorSchema CLit)m t i(W 2))<=U(poolTop m).
Local Opaque U W.
Theorem empty_literal_pool_bounded m:EmptyConstructorStores m->LiteralPoolBounded m.
Proof.
 intro Empty;destruct(empty_expr_observed m Empty)as[_[Low High]].
 pose proof(proj1(expr_lits _ _ _ Low))as LC;pose proof(proj1(expr_lits _ _ _ High))as HC.
 change(U(count(constructorSchema CLit)m(W 0))=0)in LC;change(U(count(constructorSchema CLit)m(W 1))=0)in HC.
 intros t i Tier Index;destruct(tier_small_cases t Tier)as[T|T];subst t;
 [rewrite LC in Index|rewrite HC in Index];pose proof(U_range i);lia.
Qed.
Theorem literal_pool_bounded_string m final:StringWriteFrame m final->U(poolTop m)<=U(poolTop final)->
 LiteralPoolBounded m->LiteralPoolBounded final.
Proof.
 intros Frame Top Bounds t i Tier Index;rewrite(string_constructor_count CLit m final t Tier Frame)in Index.
 rewrite !(string_constructor_field CLit m final t i _ Frame);specialize(Bounds t i Tier Index);lia.
Qed.
End AguaLArenaLiteralPoolBounded.
Print Assumptions AguaLArenaLiteralPoolBounded.empty_literal_pool_bounded.
