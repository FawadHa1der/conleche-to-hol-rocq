(** Whole actual apply_expr for bvars: its real freshness and dispatch
    derive the constructor call and the checked handle bound, then its real
    expression-ID write preserves the complete arena readback afterward. *)
From ConLeche Require Import AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontSevenStoreUpdates AguaLFrontSevenStoreUpdates.
Import AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontSevenStoreUpdates AguaLFrontSevenStoreUpdates.
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode
 AguaLArenaReadFrameStores AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLArenaBvarCallSevenStores AguaLArenaBvarCallProtected AguaLArenaProtectedObservations AguaLFrontIdFresh AguaLFrontApplyExprCode AguaLFrontApplyExprFresh
 AguaLFrontExprNodeCode AguaLFrontExprBvarAccepted AguaLFrontExprIdFrame AguaLFrontExprIdEffects AguaLFrontExprIdObserved.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode
 AguaLArenaReadFrameStores AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLArenaBvarCallSevenStores AguaLArenaBvarCallProtected AguaLArenaProtectedObservations AguaLFrontIdFresh AguaLFrontApplyExprCode AguaLFrontApplyExprFresh
 AguaLFrontExprNodeCode AguaLFrontExprBvarAccepted AguaLFrontExprIdFrame AguaLFrontExprIdEffects AguaLFrontExprIdObserved.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyBvarSevenStores.
Theorem apply_bvar_seven_stores graph p calls fuel s index a b c returned final:
 ExprObserved graph(heap s)->
 TripleExprStores graph(heap s)->
 lookup p "apply_expr"=Some(exactApplyExpr "expr_fresh" "expr_node" "expr_put")->
 lookup p "expr_fresh"=Some(exactFrontIdFresh(W 72)"esp_find")->
 lookup p "esp_find"=Some(exactMemoFind(MemoSchema 74(W 68)))->
 lookup p "expr_node"=Some(exactExprNode "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let" "node_proj" "node_const" "node_lit" "node_lit_str")->
 lookup p "intern_bvar"=Some(exactWordIntern "bvar_find" "bvar_push"(W 0)(W 2147483648))->
 lookup p "bvar_find"=Some(exactKeyedFind 23 1)->lookup p "bvar_push"=Some(completeWordPush(constructorSchema CBVar))->
 FrontExprIdClosed calls p->calls "expr_put"=true->
 invoke p(exec p fuel)"apply_expr"[W 8;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\ locals final=locals s /\ index<>W 18446744073709551615 /\ a<>W 18446744073709551615 /\
 exists graph' value,ExprObserved graph'(heap final) /\
 TripleExprStores graph'(heap final) /\
 ExprViewsExtend graph graph' /\ physicalExprView(heap final)value=Some(NodeBvar a) /\
 exists putFuel built writeValues,ConstructorFrame CBVar(heap s)(heap built) /\
 invoke p(exec p putFuel)"expr_put"[index;value]built=Ok(writeValues,final).
Proof.
 intros Observed Stores Apply Fresh Esp Node Intern Find Push Closed Allowed Run.
 pose proof(seven_bvars _ _ Stores)as Store.
 pose proof(@invoke_locals p(exec p fuel)"apply_expr"[W 8;index;a;b;c]s returned final Run)as Locals.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected p "apply_expr"[W 8;index;a;b;c]s returned final Run)|].
 destruct(expr_apply_fresh p fuel "apply_expr" "expr_fresh" "expr_node" "expr_put"(W 72)(MemoSchema 74(W 68))"esp_find"
 s(W 8)index a b c returned final Apply Fresh Esp Run)
 as[Returned[Index[FreshRun[nodeValues[afterNode[putValues[NodeRun[Fit PutRun]]]]]]]].
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected p "expr_node"[W 8;a;b;c]s nodeValues afterNode NodeRun)|].
 destruct(expr_node_bvar_accepted p fuel "expr_node" "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let"
 "node_proj" "node_const" "node_lit" "node_lit_str"s a b c nodeValues afterNode Node NodeRun)
 as[Argument[child[Child Projection]]].
 rewrite Projection in Fit;cbn[hd]in Fit.
 destruct(bvar_call_seven_stores graph p fuel "intern_bvar" "bvar_find" "bvar_push"s a child afterNode
 Observed Stores Find Push Intern Child Fit)
 as[ChildLocals[graph'[value[Values[AfterObserved[AfterStore[Ext View]]]]]]].
 pose proof(proj2(bvar_call_protected p fuel "intern_bvar" "bvar_find" "bvar_push"(W 0)(W 2147483648)s a
 (exprScratchOpen graph)(bvarRows(persistentExprs graph))(bvarRows(scratchExprs graph))child afterNode Store Find Push Intern Child))as BuiltFrame.
 destruct(front_expr_id_invoke_frame calls p "expr_put"(Datatypes.S fuel)[index;hd(W 0)nodeValues]afterNode putValues final
 Closed Allowed PutRun)as[PutLocals Frame].
 split;[exact Returned|];split;[exact Locals|];split;[exact Index|];split;[exact Argument|].
 exists graph',value;split;[exact(expr_id_observed graph' _ _ Frame AfterObserved)|];split.
 - eapply seven_stores_expr_id;[exact Frame|exact AfterStore].
 - split;[exact Ext|];split.
   + rewrite(expr_id_view graph' _ _ Frame AfterObserved value);exact View.
   + exists(Datatypes.S fuel),afterNode,putValues;split;[exact BuiltFrame|].
     rewrite Projection,Values in PutRun;exact PutRun.
Qed.
End AguaLFrontApplyBvarSevenStores.
Print Assumptions AguaLFrontApplyBvarSevenStores.apply_bvar_seven_stores.
