(** Accepted actual apply_expr for sorts supplies the real level getter,
    sort constructor and expression-ID write. Their post-state has the exact
    sort node, all old expression views and the complete metadata store. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend
 AguaLArenaColumnWordRelation AguaLArenaLevelColumnPushInvoke AguaLArenaSortInternCode AguaLArenaSortCallProtected AguaLArenaSortCallObserved
 AguaLArenaExtraConstructorFrame AguaLArenaReadFrameStores AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLFrontIdFresh AguaLFrontIdGet AguaLFrontApplyExprCode AguaLFrontApplyExprFresh AguaLFrontExprNodeCode AguaLFrontExprSortAccepted
 AguaLFrontExprIdFrame AguaLFrontExprIdEffects AguaLFrontExprIdObserved.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend
 AguaLArenaColumnWordRelation AguaLArenaLevelColumnPushInvoke AguaLArenaSortInternCode AguaLArenaSortCallProtected AguaLArenaSortCallObserved
 AguaLArenaExtraConstructorFrame AguaLArenaReadFrameStores AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLFrontIdFresh AguaLFrontIdGet AguaLFrontApplyExprCode AguaLFrontApplyExprFresh AguaLFrontExprNodeCode AguaLFrontExprSortAccepted
 AguaLFrontExprIdFrame AguaLFrontExprIdEffects AguaLFrontExprIdObserved.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplySortObserved.
Theorem apply_sort_observed graph table p calls fuel s index a b c returned final:
 ExprObserved graph(heap s)->
 WordColumnStore word ExprKind(constructorSchema CSort)59(W 0)(fun x=>x)fnvWord(heap s)(exprScratchOpen graph)
 (sortRows(persistentExprs graph))(sortRows(scratchExprs graph))->
 lookup p "apply_expr"=Some(exactApplyExpr "expr_fresh" "expr_node" "expr_put")->
 lookup p "expr_fresh"=Some(exactFrontIdFresh(W 72)"esp_find")->lookup p "esp_find"=Some(exactMemoFind(MemoSchema 74(W 68)))->
 lookup p "level_get"=Some(exactFrontIdGet 65(W 71)73 "lsp_find")->lookup p "lsp_find"=Some(exactMemoFind(MemoSchema 73(W 66)))->
 lookup p "expr_node"=Some(exactExprNode "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let" "node_proj" "node_const" "node_lit" "node_lit_str")->
 lookup p "intern_sort"=Some(exactSortIntern "sort_find" "sort_push"(W 134217728)(W 2281701376))->
 lookup p "sort_find"=Some(exactKeyedFind 17 1)->lookup p "sort_push"=Some(completeLevelColumnPush(constructorSchema CSort)59 table)->
 FrontExprIdClosed calls p->calls "expr_put"=true->
 invoke p(exec p fuel)"apply_expr"[W 9;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\ locals final=locals s /\ index<>W 18446744073709551615 /\ a<>W 18446744073709551615 /\
 exists graph' key value getFuel,
 invoke p(exec p getFuel)"level_get"[a]s=Ok([key],s) /\ ExprObserved graph'(heap final) /\
 WordColumnStore word ExprKind(constructorSchema CSort)59(W 0)(fun x=>x)fnvWord(heap final)(exprScratchOpen graph')
 (sortRows(persistentExprs graph'))(sortRows(scratchExprs graph')) /\
 ExprViewsExtend graph graph' /\ physicalExprView(heap final)value=Some(NodeSort key) /\
 exists putFuel built writeValues,ExtraConstructorFrame CSort 59(heap s)(heap built) /\
 invoke p(exec p putFuel)"expr_put"[index;value]built=Ok(writeValues,final).
Proof.
 intros Observed Store Apply Fresh Esp Level Lsp Node Intern Find Push Closed Allowed Run.
 pose proof(@invoke_locals p(exec p fuel)"apply_expr"[W 9;index;a;b;c]s returned final Run)as Locals.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected p "apply_expr"[W 9;index;a;b;c]s returned final Run)|].
 destruct(expr_apply_fresh p fuel "apply_expr" "expr_fresh" "expr_node" "expr_put"(W 72)(MemoSchema 74(W 68))"esp_find"
 s(W 9)index a b c returned final Apply Fresh Esp Run)
 as[Returned[Index[FreshRun[nodeValues[afterNode[putValues[NodeRun[Fit PutRun]]]]]]]].
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected p "expr_node"[W 9;a;b;c]s nodeValues afterNode NodeRun)|].
 destruct(expr_node_sort_accepted p fuel "expr_node" "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let"
 "node_proj" "node_const" "node_lit" "node_lit_str"65(W 71)(MemoSchema 73(W 66))"lsp_find"s a b c nodeValues afterNode Node Level Lsp NodeRun)
 as[Argument[key[child[Read[Child Projection]]]]].
 rewrite Projection in Fit;cbn[hd]in Fit.
 destruct(sort_call_observed graph table p fuel "intern_sort" "sort_find" "sort_push"s key child afterNode
 Observed Store Find Push Intern Child Fit)
 as[ChildLocals[graph'[value[Values[AfterObserved[AfterStore[Ext View]]]]]]].
 pose proof(proj2(sort_call_protected p fuel table "intern_sort" "sort_find" "sort_push"(W 134217728)(W 2281701376)s key
 (exprScratchOpen graph)(sortRows(persistentExprs graph))(sortRows(scratchExprs graph))child afterNode(proj1 Store)Find Push Intern Child))as BuiltFrame.
 destruct(front_expr_id_invoke_frame calls p "expr_put"(Datatypes.S fuel)[index;hd(W 0)nodeValues]afterNode putValues final
 Closed Allowed PutRun)as[PutLocals Frame].
 split;[exact Returned|];split;[exact Locals|];split;[exact Index|];split;[exact Argument|].
 exists graph',key,value,fuel;split;[exact Read|];split;[exact(expr_id_observed graph' _ _ Frame AfterObserved)|];split.
 - apply read_framed_word_column with(m:=heap afterNode).
   + apply front_expr_id_store_frame;exact Frame.
   + intro t;apply(front_expr_id_arrays _ _ Frame);[unfold FrontExprIdArray;cbn[In arr tierA];intuition discriminate|intro E;apply(f_equal arr)in E;discriminate].
   + exact AfterStore.
 - split;[exact Ext|];split.
   + rewrite(expr_id_view graph' _ _ Frame AfterObserved value);exact View.
   + exists(Datatypes.S fuel),afterNode,putValues;split;[exact BuiltFrame|];rewrite Projection,Values in PutRun;exact PutRun.
Qed.
End AguaLFrontApplySortObserved.
Print Assumptions AguaLFrontApplySortObserved.apply_sort_observed.
