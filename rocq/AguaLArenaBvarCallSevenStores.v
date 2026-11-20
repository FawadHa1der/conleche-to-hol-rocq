(** Real bound-variable interning preserves all ten expression record
    invariants and old views, and establishes the concrete returned bvar.
    The 32-bit bound is exactly the guard supplied by accepted apply_expr. *)
From ConLeche Require Import AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontSevenStoreUpdates AguaLFrontSevenStoreUpdates AguaLArenaSortStoreFrames.
Import AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontSevenStoreUpdates AguaLFrontSevenStoreUpdates AguaLArenaSortStoreFrames.
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke
 AguaLArenaWordInternCode AguaLArenaWordInternCorrect AguaLArenaWordInternModel AguaLArenaWordInternExtends
 AguaLArenaBvarCallProtected AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation
 AguaLArenaExprPhysicalReadback AguaLArenaExprBvarUpdate AguaLArenaExprBvarObserved AguaLArenaExprBvarExtension AguaLArenaBvarKeyView.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke
 AguaLArenaWordInternCode AguaLArenaWordInternCorrect AguaLArenaWordInternModel AguaLArenaWordInternExtends
 AguaLArenaBvarCallProtected AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation
 AguaLArenaExprPhysicalReadback AguaLArenaExprBvarUpdate AguaLArenaExprBvarObserved AguaLArenaExprBvarExtension AguaLArenaBvarKeyView.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaBvarCallSevenStores.
Theorem bvar_call_seven_stores graph p fuel name findName pushName s key values final:
 ExprObserved graph(heap s)->
 TripleExprStores graph(heap s)->
 lookup p findName=Some(exactKeyedFind 23 1)->lookup p pushName=Some(completeWordPush(constructorSchema CBVar))->
 lookup p name=Some(exactWordIntern findName pushName(W 0)(W 2147483648))->
 invoke p(exec p fuel)name[key]s=Ok(values,final)->U(hd(W 0)values)<hmodulus->
 locals final=locals s /\ exists graph' value,values=[value] /\ ExprObserved graph'(heap final) /\
 TripleExprStores graph'(heap final) /\
 ExprViewsExtend graph graph' /\ physicalExprView(heap final)value=Some(NodeBvar key).
Proof.
 intros Observed Stores Find Push Lookup Run Fit.
 pose proof(seven_bvars _ _ Stores)as Store;unfold BvarExprStore in Store.
 pose proof(proj2(bvar_call_protected p fuel name findName pushName(W 0)(W 2147483648)s key
 (exprScratchOpen graph)(bvarRows(persistentExprs graph))(bvarRows(scratchExprs graph))values final Store Find Push Lookup Run))as Frame.
 destruct(word_intern_correct word ExprKind(constructorSchema CBVar)p fuel name findName pushName(W 0)(W 2147483648)
 s key values final(exprScratchOpen graph)(bvarRows(persistentExprs graph))(bvarRows(scratchExprs graph))(W 0)
 (constructor_schema_wf CBVar)eq_refl ltac:(split;reflexivity)Store Find Push Lookup Run)
 as[Locals[value[Values Post]]].
 rewrite Values in Fit;cbn[hd]in Fit.
 pose proof(word_intern_extends word ExprKind(constructorSchema CBVar)key(W 0)(exprScratchOpen graph)
 (bvarRows(persistentExprs graph))(bvarRows(scratchExprs graph)))as Extend.
 pose proof(word_intern_key word ExprKind(constructorSchema CBVar)key(W 0)(exprScratchOpen graph)
 (bvarRows(persistentExprs graph))(bvarRows(scratchExprs graph)))as Key.
 destruct(wordInternModel word ExprKind(constructorSchema CBVar)key(W 0)(exprScratchOpen graph)
 (bvarRows(persistentExprs graph))(bvarRows(scratchExprs graph)))as[[handle persistent]scratch]eqn:Model.
 destruct Post as[Decoded After];destruct Extend as[EP ES].
 pose proof(bvar_update_observed graph(heap s)(heap final)persistent scratch Observed Frame After)as AfterObserved.
 split;[exact Locals|];exists(exprBvarUpdate graph persistent scratch),value;split;[exact Values|];split;[exact AfterObserved|];split;[eapply seven_stores_bvar;[exact Stores|exact Frame|exact After]|];split.
 - apply bvar_update_extends;assumption.
 - rewrite(expr_view_readback _ _ value AfterObserved);rewrite <-Decoded in Key.
   destruct After as[_[Open[P[S Rest]]]];destruct Key as[Found|[Active Found]].
   + apply(bvar_key_view(exprBvarUpdate graph persistent scratch)(heap final)(W 0)key value);
     [reflexivity|exact Fit|exact P|exact Found|reflexivity].
   + apply(bvar_key_view(exprBvarUpdate graph persistent scratch)(heap final)(W 1)key value);
     [reflexivity|exact Fit|exact S|exact Found|exact Active].
Qed.
End AguaLArenaBvarCallSevenStores.
Print Assumptions AguaLArenaBvarCallSevenStores.bvar_call_seven_stores.
