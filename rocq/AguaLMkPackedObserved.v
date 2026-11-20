(** Actual metadata wrappers compose the real packed constructor semantics
    and metadata writes, preserving every expression's defined physical view. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackedPushInvoke
 AguaLArenaPackedInternCode AguaLArenaWordInternModel AguaLArenaPackedInternCallProtected AguaLArenaPackedExprCallObserved
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension
 AguaLArenaExprPackedUpdate AguaLArenaReadFrameStores AguaLArenaExtraConstructorFrame
 AguaLHeapReadOnly AguaLMetadataEffects AguaLMkPackedCode AguaLMkPackedAccepted AguaLMkPackedLayout AguaLMetadataReadFrame AguaLMetadataExtraFrame.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackedPushInvoke
 AguaLArenaPackedInternCode AguaLArenaWordInternModel AguaLArenaPackedInternCallProtected AguaLArenaPackedExprCallObserved
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension
 AguaLArenaExprPackedUpdate AguaLArenaReadFrameStores AguaLArenaExtraConstructorFrame
 AguaLHeapReadOnly AguaLMetadataEffects AguaLMkPackedCode AguaLMkPackedAccepted AguaLMkPackedLayout AguaLMetadataReadFrame AguaLMetadataExtraFrame.
Unset Implicit Arguments.
Module AguaLMkPackedObserved.
Local Opaque U W exec invoke.
Theorem mk_packed_observed k graph readName fd p fuel name internName findName pushName pb sb first second update s a b values final:
 WordBases(constructorSchema(packedExprConstructor k))pb sb->ExprObserved graph(heap s)->
 PairStore word ExprKind(constructorSchema(packedExprConstructor k))
 (packedFieldLow(constructorSchema(packedExprConstructor k)))(packedFieldHigh(constructorSchema(packedExprConstructor k)))fnvPair
 (heap s)(exprScratchOpen graph)(packedExprRows k(persistentExprs graph))(packedExprRows k(scratchExprs graph))->
 lookup p readName=Some fd->heapReadOnlyb(body fd)=true->metadataSafeb(packedMetadataColumn k)5 readName update=true->
 lookup p name=Some(exactMkPacked internName first second update)->
 lookup p findName=Some(exactKeyedFind(slotArray(constructorSchema(packedExprConstructor k)))2)->
 lookup p pushName=Some(completePackedPush(constructorSchema(packedExprConstructor k)))->
 lookup p internName=Some(exactPackedIntern findName pushName pb sb)->
 invoke p(exec p fuel)name[a;b]s=Ok(values,final)->(U(hd(W 0)values)<hmodulus)%Z->
 locals final=locals s /\ExtraConstructorFrame(packedExprConstructor k)(packedMetadataColumn k)(heap s)(heap final) /\
 exists graph' value,values=[value] /\ExprObserved graph'(heap final) /\
 PairStore word ExprKind(constructorSchema(packedExprConstructor k))
 (packedFieldLow(constructorSchema(packedExprConstructor k)))(packedFieldHigh(constructorSchema(packedExprConstructor k)))fnvPair
 (heap final)(exprScratchOpen graph')(packedExprRows k(persistentExprs graph'))(packedExprRows k(scratchExprs graph')) /\
 ExprViewsExtend graph graph' /\physicalExprView(heap final)value=Some(packedExprNode k a b).
Proof.
 intros Bases Observed Store ReadLookup ReadOnly Safe Lookup Find Push Intern Run Fit.
 destruct(mk_packed_invoke_accepted(packedMetadataColumn k)readName fd p fuel name internName first second update s a b values final
 ReadLookup ReadOnly Safe Lookup Run)as[Locals[childFuel[prepared[interned[returned[Prepared[Call[Values Metadata]]]]]]]].
 assert(Before:ExprObserved graph(heap prepared))by(rewrite Prepared;exact Observed).
 assert(BeforeStore:PairStore word ExprKind(constructorSchema(packedExprConstructor k))
 (packedFieldLow(constructorSchema(packedExprConstructor k)))(packedFieldHigh(constructorSchema(packedExprConstructor k)))fnvPair
 (heap prepared)(exprScratchOpen graph)(packedExprRows k(persistentExprs graph))(packedExprRows k(scratchExprs graph)))by(rewrite Prepared;exact Store).
 rewrite Values in Fit;cbn[hd]in Fit.
 destruct(packed_expr_call_observed k graph p childFuel internName findName pushName pb sb prepared a b returned interned
 Bases Before BeforeStore Find Push Intern Call Fit)as[_[graph'[value[Returned[AfterObserved[AfterStore[Extend View]]]]]]].
 pose proof(proj2(packed_intern_call_protected word ExprKind(packedExprConstructor k)p childFuel internName findName pushName pb sb prepared a b
 (exprScratchOpen graph)(packedExprRows k(persistentExprs graph))(packedExprRows k(scratchExprs graph))returned interned
 ltac:(destruct k;reflexivity)BeforeStore Find Push Intern Call))as Constructor.
 rewrite Prepared in Constructor.
 pose proof(packed_metadata_expr k graph' _ _ Metadata AfterObserved)as FinalObserved.
 split;[exact Locals|];split.
 - eapply extra_frame_trans.
   + apply constructor_extra_frame;exact Constructor.
   + apply metadata_extra_frame;[destruct k;discriminate|exact Metadata].
 - exists graph',value;split;[rewrite Values,Returned;reflexivity|];split;[exact FinalObserved|];split.
   + apply read_framed_packed_store with(m:=heap interned);[apply packed_metadata_store_frame with(k:=k);exact Metadata|exact AfterStore].
   + split;[exact Extend|].
     rewrite(expr_view_readback _ _ value FinalObserved),<-(expr_view_readback _ _ value AfterObserved);exact View.
Qed.
End AguaLMkPackedObserved.
Print Assumptions AguaLMkPackedObserved.mk_packed_observed.
