(** The actual guarded mk_let/mk_proj call, including real der_b prefix,
    collision/growth interning and metadata writes, establishes physical view. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension
 AguaLArenaTripleExprLayout AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTripleInternCode AguaLArenaTripleExprCallObserved
 AguaLArenaExtraConstructorFrame AguaLHeapReadOnly AguaLReadOnlyCallPrefix AguaLMetadataEffects AguaLMkTripleAccepted AguaLMkTripleGuard AguaLMetadataTripleReadFrame AguaLMetadataExtraFrame.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension
 AguaLArenaTripleExprLayout AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTripleInternCode AguaLArenaTripleExprCallObserved
 AguaLArenaExtraConstructorFrame AguaLHeapReadOnly AguaLReadOnlyCallPrefix AguaLMetadataEffects AguaLMkTripleAccepted AguaLMkTripleGuard AguaLMetadataTripleReadFrame AguaLMetadataExtraFrame.
Unset Implicit Arguments.
Module AguaLMkTripleObserved.
Local Opaque U W exec invoke.
Theorem mk_triple_observed kind graph readName fd p fuel name total rest internName findName pushName pb sb keep update s a b c values final:
 WordBases(constructorSchema(tripleExprConstructor kind))pb sb->ExprObserved graph(heap s)->
 TripleStore kind(heap s)(exprScratchOpen graph)(tripleExprRows kind(persistentExprs graph))(tripleExprRows kind(scratchExprs graph))->
 lookup p readName=Some fd->heapReadOnlyb(body fd)=true->
 forallb(readPrefixSafeb[0%nat;1%nat;2%nat]readName)(mkTripleGuard kind::rest)=true->
 metadataSafeb(tripleMetadataColumn kind)keep readName update=true->
 lookup p name=Some(exactMkTriple total(mkTripleGuard kind::rest)internName keep update)->
 lookup p findName=Some(exactTripleFind kind)->lookup p pushName=Some(completeTriplePush kind)->
 lookup p internName=Some(exactTripleIntern kind findName pushName pb sb)->
 invoke p(exec p fuel)name[a;b;c]s=Ok(values,final)->(U(hd(W 0)values)<hmodulus)%Z->
 locals final=locals s /\ExtraConstructorFrame(tripleExprConstructor kind)(tripleMetadataColumn kind)(heap s)(heap final) /\
 exists graph' value,values=[value] /\ExprObserved graph'(heap final) /\
 TripleStore kind(heap final)(exprScratchOpen graph')(tripleExprRows kind(persistentExprs graph'))(tripleExprRows kind(scratchExprs graph')) /\
 ExprViewsExtend graph graph' /\physicalExprView(heap final)value=Some(tripleExprNode kind a b c).
Proof.
 intros Bases Observed Store ReadLookup ReadOnly Prefix Safe Lookup Find Push Intern Run Fit.
 pose proof(mk_triple_invoke_fits kind p fuel name total rest internName keep update s a b c values final Lookup Run)as Args.
 destruct(mk_triple_invoke_accepted(tripleMetadataColumn kind)total keep readName fd p fuel name(mkTripleGuard kind::rest)internName update s a b c values final
 ReadLookup ReadOnly Prefix Safe Lookup Run)as[Locals[childFuel[prepared[interned[returned[Prepared[Call[Values Metadata]]]]]]]].
 assert(Before:ExprObserved graph(heap prepared))by(rewrite Prepared;exact Observed).
 assert(BeforeStore:TripleStore kind(heap prepared)(exprScratchOpen graph)(tripleExprRows kind(persistentExprs graph))(tripleExprRows kind(scratchExprs graph)))by(rewrite Prepared;exact Store).
 rewrite Values in Fit;cbn[hd]in Fit.
 destruct(triple_expr_call_observed kind graph p childFuel internName findName pushName pb sb prepared a b c returned interned
 Args Bases Before BeforeStore Find Push Intern Call Fit)as[_[Constructor[graph'[value[Returned[AfterObserved[AfterStore[Extend View]]]]]]]].
 rewrite Prepared in Constructor.
 pose proof(triple_metadata_expr kind graph' _ _ Metadata AfterObserved)as FinalObserved.
 split;[exact Locals|];split.
 - eapply extra_frame_trans.
   + apply constructor_extra_frame;exact Constructor.
   + apply metadata_extra_frame;[destruct kind;discriminate|exact Metadata].
 - exists graph',value;split;[rewrite Values,Returned;reflexivity|];split;[exact FinalObserved|];split.
   + apply read_framed_triple_store with(m:=heap interned);[apply triple_metadata_store_frame with(kind:=kind);exact Metadata|exact AfterStore].
   + split;[exact Extend|].
     rewrite(expr_view_readback _ _ value FinalObserved),<-(expr_view_readback _ _ value AfterObserved);exact View.
Qed.
End AguaLMkTripleObserved.
Print Assumptions AguaLMkTripleObserved.mk_triple_observed.
