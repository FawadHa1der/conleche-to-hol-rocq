(** Actual apply_expr for application, lambda and forall derives both child
    source-ID reads and constructor execution, then preserves arena meanings
    through the real source-ID insertion. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode
 AguaLArenaReadFrameStores AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLArenaPackedExprCallObserved AguaLArenaPackedInternCallProtected AguaLArenaExprPackedUpdate AguaLArenaProtectedObservations AguaLFrontIdFresh AguaLFrontApplyExprCode AguaLFrontApplyExprFresh
 AguaLFrontExprNodeCode AguaLFrontPackedDispatch AguaLFrontExprPackedAccepted AguaLFrontNodeBinCode AguaLFrontIdGet AguaLFrontExprIdFrame AguaLFrontExprIdEffects AguaLFrontExprIdObserved AguaLHeapReadOnly AguaLMetadataEffects AguaLMkPackedCode AguaLMkPackedObserved AguaLMkPackedLayout AguaLArenaExtraConstructorFrame.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode
 AguaLArenaReadFrameStores AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLArenaPackedExprCallObserved AguaLArenaPackedInternCallProtected AguaLArenaExprPackedUpdate AguaLArenaProtectedObservations AguaLFrontIdFresh AguaLFrontApplyExprCode AguaLFrontApplyExprFresh
 AguaLFrontExprNodeCode AguaLFrontPackedDispatch AguaLFrontExprPackedAccepted AguaLFrontNodeBinCode AguaLFrontIdGet AguaLFrontExprIdFrame AguaLFrontExprIdEffects AguaLFrontExprIdObserved AguaLHeapReadOnly AguaLMetadataEffects AguaLMkPackedCode AguaLMkPackedObserved AguaLMkPackedLayout AguaLArenaExtraConstructorFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyPackedObserved.
Local Opaque U W.
Theorem apply_packed_observed k graph p calls fuel fd first second update s index a b c returned final:
 ExprObserved graph(heap s)->
 PairStore word ExprKind(constructorSchema(packedExprConstructor k))
 (packedFieldLow(constructorSchema(packedExprConstructor k)))(packedFieldHigh(constructorSchema(packedExprConstructor k)))fnvPair
 (heap s)(exprScratchOpen graph)(packedExprRows k(persistentExprs graph))(packedExprRows k(scratchExprs graph))->
 lookup p "apply_expr"=Some(exactApplyExpr "expr_fresh" "expr_node" "expr_put")->
 lookup p "expr_fresh"=Some(exactFrontIdFresh(W 72)"esp_find")->
 lookup p "esp_find"=Some(exactMemoFind(MemoSchema 74(W 68)))->
 lookup p "expr_get"=Some(exactFrontIdGet 66(W 72)74"esp_find")->
 lookup p "expr_node"=Some(exactExprNode "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let" "node_proj" "node_const" "node_lit" "node_lit_str")->
 lookup p "node_bin"=Some(exactNodeBin "expr_get" "mk_app" "mk_lam" "mk_forall")->
 lookup p "der_b"=Some fd->heapReadOnlyb(body fd)=true->metadataSafeb(packedMetadataColumn k)5 "der_b" update=true->
 lookup p(packedConstructorName k "mk_app" "mk_lam" "mk_forall")=
 Some(exactMkPacked(packedConstructorName k "intern_app" "intern_lam" "intern_forall")first second update)->
 lookup p(packedConstructorName k "intern_app" "intern_lam" "intern_forall")=
 Some(exactPackedIntern(packedConstructorName k "app_find" "lam_find" "forall_find")
 (packedConstructorName k "app_push" "lam_push" "forall_push")(packedPersistentBase k)(packedScratchBase k))->
 lookup p(packedConstructorName k "app_find" "lam_find" "forall_find")=Some(exactKeyedFind(slotArray(constructorSchema(packedExprConstructor k)))2)->
 lookup p(packedConstructorName k "app_push" "lam_push" "forall_push")=Some(completePackedPush(constructorSchema(packedExprConstructor k)))->
 FrontExprIdClosed calls p->calls "expr_put"=true->
 invoke p(exec p fuel)"apply_expr"[packedSourceTag k;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\ locals final=locals s /\ index<>W 18446744073709551615 /\
 a<>W 18446744073709551615 /\ b<>W 18446744073709551615 /\
 exists graph' av bv value getFuel,
 invoke p(exec p getFuel)"expr_get"[a]s=Ok([av],s) /\
 invoke p(exec p getFuel)"expr_get"[b]s=Ok([bv],s) /\
 ExprObserved graph'(heap final) /\
 PairStore word ExprKind(constructorSchema(packedExprConstructor k))
 (packedFieldLow(constructorSchema(packedExprConstructor k)))(packedFieldHigh(constructorSchema(packedExprConstructor k)))fnvPair
 (heap final)(exprScratchOpen graph')(packedExprRows k(persistentExprs graph'))(packedExprRows k(scratchExprs graph')) /\
 ExprViewsExtend graph graph' /\ physicalExprView(heap final)value=Some(packedExprNode k av bv) /\
 exists putFuel built writeValues,ExtraConstructorFrame(packedExprConstructor k)(packedMetadataColumn k)(heap s)(heap built) /\
 invoke p(exec p putFuel)"expr_put"[index;value]built=Ok(writeValues,final).
Proof.
 intros Observed Store Apply Fresh Esp Get Node Bin ReadLookup ReadOnly Safe Mk Intern Find Push Closed Allowed Run.
 pose proof(@invoke_locals p(exec p fuel)"apply_expr"[packedSourceTag k;index;a;b;c]s returned final Run)as Locals.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 destruct(expr_apply_fresh p fuel "apply_expr" "expr_fresh" "expr_node" "expr_put"(W 72)(MemoSchema 74(W 68))"esp_find"
 s(packedSourceTag k)index a b c returned final Apply Fresh Esp Run)
 as[Returned[Index[FreshRun[nodeValues[afterNode[putValues[NodeRun[Fit PutRun]]]]]]]].
 destruct(expr_node_packed_accepted k p fuel "expr_node" "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let"
 "node_proj" "node_const" "node_lit" "node_lit_str" "expr_get" "mk_app" "mk_lam" "mk_forall" 66(W 72)
 (MemoSchema 74(W 68))"esp_find"s a b c nodeValues afterNode Node Bin Get Esp NodeRun)
 as[ArgumentA[ArgumentB[childFuel[av[bv[child[ReadA[ReadB[Child Projection]]]]]]]]].
 rewrite Projection in Fit;cbn[hd]in Fit.
 destruct(mk_packed_observed k graph "der_b" fd p childFuel
 (packedConstructorName k "mk_app" "mk_lam" "mk_forall")
 (packedConstructorName k "intern_app" "intern_lam" "intern_forall")
 (packedConstructorName k "app_find" "lam_find" "forall_find")
 (packedConstructorName k "app_push" "lam_push" "forall_push")(packedPersistentBase k)(packedScratchBase k)first second update s av bv child afterNode
 ltac:(destruct k;split;reflexivity)Observed Store ReadLookup ReadOnly Safe Mk Find Push Intern Child Fit)
 as[ChildLocals[BuiltFrame[graph'[value[Values[AfterObserved[AfterStore[Ext View]]]]]]]].
 destruct(front_expr_id_invoke_frame calls p "expr_put"fuel[index;hd(W 0)nodeValues]afterNode putValues final
 Closed Allowed PutRun)as[PutLocals Frame].
 split;[exact Returned|];split;[exact Locals|];split;[exact Index|];split;[exact ArgumentA|];split;[exact ArgumentB|].
 exists graph',av,bv,value,childFuel;split;[exact ReadA|];split;[exact ReadB|];split.
 - exact(expr_id_observed graph' _ _ Frame AfterObserved).
 - split.
   + apply read_framed_packed_store with(m:=heap afterNode);[apply front_expr_id_store_frame;exact Frame|exact AfterStore].
   + split;[exact Ext|];split.
     * rewrite(expr_id_view graph' _ _ Frame AfterObserved value);exact View.
     * exists fuel,afterNode,putValues;split;[exact BuiltFrame|].
       rewrite Projection,Values in PutRun;exact PutRun.
Qed.
End AguaLFrontApplyPackedObserved.
Print Assumptions AguaLFrontApplyPackedObserved.apply_packed_observed.
