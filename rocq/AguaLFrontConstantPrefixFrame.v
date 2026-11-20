(** Exact composite footprint before intern_const: pool hydration followed
    by list interning. Old expression observations and the complete constant
    store survive this prefix, including existing literal pool slices. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandle AguaLArenaGrowHash
 AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaLiteralPoolBounded AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
 AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLArenaColumnPackedRelation
 AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprReadFrame
 AguaLFrontStringWriteFrame AguaLFrontStringLevelFrame AguaLFrontStringExprObserved.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandle AguaLArenaGrowHash
 AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaLiteralPoolBounded AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
 AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLArenaColumnPackedRelation
 AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprReadFrame
 AguaLFrontStringWriteFrame AguaLFrontStringLevelFrame AguaLFrontStringExprObserved.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontConstantPrefixFrame.
Definition ConstantPrefixFrame m final:=exists written,StringWriteFrame m written /\PoolPrefixAgree m written(poolTop m) /\
 U(poolTop m)<=U(poolTop written) /\ExtraConstructorFrame CLevels 58 written final.
Definition ConstExprStore graph m:=PackedColumnStore word ExprKind(constructorSchema CConst)60(W 0)(fun x=>x)fnvPair
 m(exprScratchOpen graph)(constRows(persistentExprs graph))(constRows(scratchExprs graph)).
Theorem universe_list_other_expr_rows A rows c make m final t:CLevels<>c->ExtraConstructorFrame CLevels 58 m final->U t<2->
 ExprRowsObserved A rows c make m t->ExprRowsObserved A rows c make final t.
Proof.
 intros Different Frame Tier Before;apply expr_rows_read_frame with(m:=m);[exact Tier| | |exact Before].
 - apply extra_store_read_frame with(c:=CLevels)(col:=58%nat);[exact Different|destruct c;discriminate|destruct c;discriminate|exact Frame].
 - apply extra_pool_read with(c:=CLevels)(col:=58%nat);[discriminate|exact Frame].
Qed.
Theorem universe_list_expr_tier rows m final t:ExtraConstructorFrame CLevels 58 m final->U t<2->
 ExprTierObserved rows m t->ExprTierObserved rows final t.
Proof.
 intros Frame Tier Before;constructor;eapply universe_list_other_expr_rows;try discriminate;try exact Frame;try exact Tier;
 first[exact(expr_bvars rows m t Before)|exact(expr_fvars rows m t Before)|exact(expr_sorts rows m t Before)|
 exact(expr_consts rows m t Before)|exact(expr_apps rows m t Before)|exact(expr_lams rows m t Before)|exact(expr_foralls rows m t Before)|
 exact(expr_lets rows m t Before)|exact(expr_lits rows m t Before)|exact(expr_projs rows m t Before)].
Qed.
Theorem universe_list_expr_observed graph m final:ExtraConstructorFrame CLevels 58 m final->ExprObserved graph m->ExprObserved graph final.
Proof.
 intros Frame[Open[P S]];split.
 - rewrite(extra_control _ _ _ _ Frame)by discriminate;exact Open.
 - split;eapply universe_list_expr_tier;try exact Frame;try reflexivity;assumption.
Qed.
Theorem universe_list_const_store graph m final:ExtraConstructorFrame CLevels 58 m final->ConstExprStore graph m->ConstExprStore graph final.
Proof.
 intros Frame Store;eapply read_framed_packed_column;[| |exact Store].
 - apply extra_store_read_frame with(c:=CLevels)(col:=58%nat);try discriminate;exact Frame.
 - intro t;apply(extra_arrays _ _ _ _ Frame);try discriminate;intro E;apply(f_equal arr)in E;discriminate.
Qed.
Theorem constant_prefix_observed graph m final:ConstantPrefixFrame m final->LiteralPoolBounded m->ExprObserved graph m->ExprObserved graph final.
Proof.
 intros[written[Pool[Prefix[Top Intern]]]]Bounds Observed;apply universe_list_expr_observed with(m:=written);[exact Intern|].
 exact(string_expr_observed graph m written Pool Prefix Bounds Observed).
Qed.
Theorem constant_prefix_store graph m final:ConstantPrefixFrame m final->ConstExprStore graph m->ConstExprStore graph final.
Proof.
 intros[written[Pool[Prefix[Top Intern]]]]Store;apply universe_list_const_store with(m:=written);[exact Intern|].
 eapply string_packed_column;try discriminate;[exact Pool|exact Store].
Qed.
End AguaLFrontConstantPrefixFrame.
Print Assumptions AguaLFrontConstantPrefixFrame.constant_prefix_observed.
Print Assumptions AguaLFrontConstantPrefixFrame.constant_prefix_store.
