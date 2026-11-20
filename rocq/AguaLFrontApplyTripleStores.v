(** Actual apply_expr let/projection reaches the real wrapper and interner,
    preserves all seven complete stores, then performs the real source-ID put. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLArenaTripleExprLayout AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTripleInternCode AguaLFrontTripleExprStores
 AguaLFrontIdFresh AguaLFrontApplyExprCode AguaLFrontApplyExprFresh AguaLFrontExprNodeCode AguaLFrontNodeLetCode AguaLFrontNodeProjCode
 AguaLFrontExprTripleAccepted AguaLFrontIdGet AguaLFrontExprIdFrame AguaLFrontExprIdEffects AguaLFrontExprIdObserved
 AguaLHeapReadOnly AguaLReadOnlyCallPrefix AguaLMetadataEffects AguaLMkTripleAccepted AguaLMkTripleGuard AguaLMetadataTripleReadFrame AguaLMkTripleStores AguaLArenaExtraConstructorFrame.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLArenaTripleExprLayout AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTripleInternCode AguaLFrontTripleExprStores
 AguaLFrontIdFresh AguaLFrontApplyExprCode AguaLFrontApplyExprFresh AguaLFrontExprNodeCode AguaLFrontNodeLetCode AguaLFrontNodeProjCode
 AguaLFrontExprTripleAccepted AguaLFrontIdGet AguaLFrontExprIdFrame AguaLFrontExprIdEffects AguaLFrontExprIdObserved
 AguaLHeapReadOnly AguaLReadOnlyCallPrefix AguaLMetadataEffects AguaLMkTripleAccepted AguaLMkTripleGuard AguaLMetadataTripleReadFrame AguaLMkTripleStores AguaLArenaExtraConstructorFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyTripleStores.
Local Opaque U W.
Theorem apply_triple_stores kind graph p calls fuel fd rest update s index a b c returned final:
 ExprObserved graph(heap s)->TripleExprStores graph(heap s)->
 lookup p "apply_expr"=Some(exactApplyExpr "expr_fresh" "expr_node" "expr_put")->
 lookup p "expr_fresh"=Some(exactFrontIdFresh(W 72)"esp_find")->
 lookup p "esp_find"=Some(exactMemoFind(MemoSchema 74(W 68)))->
 lookup p "expr_get"=Some(exactFrontIdGet 66(W 72)74"esp_find")->
 lookup p "name_get"=Some(exactFrontIdGet 64(W 70)72"nsp_find")->
 lookup p "nsp_find"=Some(exactMemoFind(MemoSchema 72(W 64)))->
 lookup p "expr_node"=Some(exactExprNode "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let" "node_proj" "node_const" "node_lit" "node_lit_str")->
 lookup p "node_let"=Some(exactNodeLet "expr_get" "mk_let")->lookup p "node_proj"=Some(exactNodeProj "name_get" "expr_get" "mk_proj")->
 lookup p "der_b"=Some fd->heapReadOnlyb(body fd)=true->
 forallb(readPrefixSafeb[0%nat;1%nat;2%nat]"der_b")(mkTripleGuard kind::rest)=true->
 metadataSafeb(tripleMetadataColumn kind)(tripleMkKeep kind)"der_b" update=true->
 lookup p(tripleName kind "mk_let" "mk_proj")=Some(exactMkTriple(tripleMkTotal kind)(mkTripleGuard kind::rest)
 (tripleName kind "intern_letE" "intern_proj")(tripleMkKeep kind)update)->
 lookup p(tripleName kind "intern_letE" "intern_proj")=Some(exactTripleIntern kind(tripleName kind "letE_find" "proj_find")
 (tripleName kind "letE_push" "proj_push")(triplePersistentBase kind)(tripleScratchBase kind))->
 lookup p(tripleName kind "letE_find" "proj_find")=Some(exactTripleFind kind)->
 lookup p(tripleName kind "letE_push" "proj_push")=Some(completeTriplePush kind)->
 FrontExprIdClosed calls p->calls "expr_put"=true->
 invoke p(exec p fuel)"apply_expr"[tripleSourceTag kind;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\index<>W 18446744073709551615 /\
 a<>W 18446744073709551615 /\b<>W 18446744073709551615 /\c<>W 18446744073709551615 /\
 exists graph' av bv cv value getFuel,TripleSourceReads kind p getFuel "name_get" "expr_get" s a b c av bv cv /\
 ExprObserved graph'(heap final) /\TripleExprStores graph'(heap final) /\
 ExprViewsExtend graph graph' /\physicalExprView(heap final)value=Some(tripleExprNode kind av bv cv) /\
 exists putFuel built writeValues,ExtraConstructorFrame(tripleExprConstructor kind)(tripleMetadataColumn kind)(heap s)(heap built) /\
 invoke p(exec p putFuel)"expr_put"[index;value]built=Ok(writeValues,final).
Proof.
 intros Observed Store Apply Fresh Esp Get NameGet NameFind Node Let Proj ReadLookup ReadOnly Prefix Safe Mk Intern Find Push Closed Allowed Run.
 pose proof(@invoke_locals p(exec p fuel)"apply_expr"[tripleSourceTag kind;index;a;b;c]s returned final Run)as Locals.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 destruct(expr_apply_fresh p fuel "apply_expr" "expr_fresh" "expr_node" "expr_put"(W 72)(MemoSchema 74(W 68))"esp_find"
 s(tripleSourceTag kind)index a b c returned final Apply Fresh Esp Run)
 as[Returned[Index[FreshRun[nodeValues[afterNode[putValues[NodeRun[Fit PutRun]]]]]]]].
 destruct(expr_node_triple_accepted kind p fuel "expr_node" "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let"
 "node_proj" "node_const" "node_lit" "node_lit_str" "name_get" "expr_get" "mk_let" "mk_proj" 64(W 70)(MemoSchema 72(W 64))"nsp_find"
 66(W 72)(MemoSchema 74(W 68))"esp_find"s a b c nodeValues afterNode Node Let Proj NameGet NameFind Get Esp NodeRun)
 as[ArgumentA[ArgumentB[ArgumentC[childFuel[av[bv[cv[child[Reads[Child Projection]]]]]]]]]].
 rewrite Projection in Fit;cbn[hd]in Fit.
 destruct(mk_triple_stores kind graph "der_b" fd p childFuel(tripleName kind "mk_let" "mk_proj")(tripleMkTotal kind)rest
 (tripleName kind "intern_letE" "intern_proj")(tripleName kind "letE_find" "proj_find")(tripleName kind "letE_push" "proj_push")
 (triplePersistentBase kind)(tripleScratchBase kind)(tripleMkKeep kind)update s av bv cv child afterNode
 ltac:(destruct kind;split;reflexivity)Observed Store ReadLookup ReadOnly Prefix Safe Mk Find Push Intern Child Fit)
 as[ChildLocals[BuiltFrame[graph'[value[Values[AfterObserved[AfterStore[Ext View]]]]]]]].
 destruct(front_expr_id_invoke_frame calls p "expr_put"fuel[index;hd(W 0)nodeValues]afterNode putValues final Closed Allowed PutRun)as[PutLocals Frame].
 split;[exact Returned|];split;[exact Locals|];split;[exact Index|];split;[exact ArgumentA|];split;[exact ArgumentB|];split;[exact ArgumentC|].
 exists graph',av,bv,cv,value,childFuel;split;[exact Reads|];split.
 - exact(expr_id_observed graph' _ _ Frame AfterObserved).
 - split;[apply triple_stores_id with(m:=heap afterNode);assumption|];split;[exact Ext|];split.
   + rewrite(expr_id_view graph' _ _ Frame AfterObserved value);exact View.
   + exists fuel,afterNode,putValues;split;[exact BuiltFrame|];rewrite Projection,Values in PutRun;exact PutRun.
Qed.
End AguaLFrontApplyTripleStores.
Print Assumptions AguaLFrontApplyTripleStores.apply_triple_stores.
