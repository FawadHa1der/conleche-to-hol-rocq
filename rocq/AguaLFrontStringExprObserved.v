(** Allocating a new pool slice preserves all ten existing expression
    observations, including arbitrary-precision natural and string literals. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolReadback AguaLArenaPairFields
 AguaLArenaNamePoolBytes AguaLArenaUniverseListPoolBounded AguaLArenaLiteralPoolBounded
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation
 AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolReadback AguaLArenaPairFields
 AguaLArenaNamePoolBytes AguaLArenaUniverseListPoolBounded AguaLArenaLiteralPoolBounded
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation
 AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStringExprObserved.
Local Opaque U W.
Theorem expr_pool_words_agree m offset length:exprPoolWords m offset length=poolWords m offset length.
Proof. unfold exprPoolWords,poolWords;change(W 0)with(W(Z.of_nat 0));rewrite pool_words_sequence;reflexivity. Qed.
Theorem string_literal_live m final t i:StringWriteFrame m final->PoolPrefixAgree m final(poolTop m)->LiteralPoolBounded m->
 U t<2->U i<U(count(constructorSchema CLit)m t)->physicalExprLiteral final t i=physicalExprLiteral m t i.
Proof.
 intros Frame Prefix Bounds Tier Index;unfold physicalExprLiteral;rewrite !(string_constructor_field CLit m final t i _ Frame).
 rewrite !expr_pool_words_agree,(pool_words_prefix m final(poolTop m)_ _ Prefix(Bounds t i Tier Index)),
  (name_pool_bytes_prefix m final(poolTop m)_ _ Prefix(Bounds t i Tier Index));reflexivity.
Qed.
Theorem string_expr_fields_live c m final t i:StringWriteFrame m final->PoolPrefixAgree m final(poolTop m)->LiteralPoolBounded m->
 U t<2->U i<U(count(constructorSchema c)m t)->exprRecordFields c final t i=exprRecordFields c m t i.
Proof.
 intros Frame Prefix Bounds Tier Index;destruct c;cbn[exprRecordFields];unfold packedFieldLow,packedFieldHigh;
 repeat rewrite(string_constructor_field _ m final t i _ Frame);try reflexivity.
 now rewrite(string_literal_live m final t i Frame Prefix Bounds Tier Index).
Qed.
Theorem string_expr_rows A rows c make m final t:StringWriteFrame m final->PoolPrefixAgree m final(poolTop m)->LiteralPoolBounded m->
 U t<2->ExprRowsObserved A rows c make m t->ExprRowsObserved A rows c make final t.
Proof.
 intros Frame Prefix Bounds Tier[Count Fields];split.
 - rewrite(string_constructor_count c m final t Tier Frame);exact Count.
 - intros i key Row;rewrite(string_expr_fields_live c m final t i Frame Prefix Bounds Tier);[apply Fields;exact Row|].
   rewrite Count;assert(Inside:(Z.to_nat(U i)<List.length(nodes rows))%nat)by(apply nth_error_Some;rewrite Row;discriminate).
   pose proof(U_range i);lia.
Qed.
Theorem string_expr_tier rows m final t:StringWriteFrame m final->PoolPrefixAgree m final(poolTop m)->LiteralPoolBounded m->
 U t<2->ExprTierObserved rows m t->ExprTierObserved rows final t.
Proof.
 intros Frame Prefix Bounds Tier Before;constructor;eapply string_expr_rows;try exact Frame;try exact Prefix;try exact Bounds;try exact Tier;
 first[exact(expr_bvars rows m t Before)|exact(expr_fvars rows m t Before)|exact(expr_sorts rows m t Before)|
 exact(expr_consts rows m t Before)|exact(expr_apps rows m t Before)|exact(expr_lams rows m t Before)|exact(expr_foralls rows m t Before)|
 exact(expr_lets rows m t Before)|exact(expr_lits rows m t Before)|exact(expr_projs rows m t Before)].
Qed.
Theorem string_expr_observed graph m final:StringWriteFrame m final->PoolPrefixAgree m final(poolTop m)->LiteralPoolBounded m->
 ExprObserved graph m->ExprObserved graph final.
Proof.
 intros Frame Prefix Bounds[Open[P S]];split;[rewrite(string_open m final Frame);exact Open|].
 split;eapply string_expr_tier;try exact Frame;try exact Prefix;try exact Bounds;try reflexivity;assumption.
Qed.
End AguaLFrontStringExprObserved.
Print Assumptions AguaLFrontStringExprObserved.string_expr_observed.
