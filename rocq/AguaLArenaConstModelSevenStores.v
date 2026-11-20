(** The independently proved constant interner table result determines its
    exact physical node and extends all old expression handles. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash AguaLArenaColumnPackedRelation
 AguaLArenaPackedInternModel AguaLArenaPackedInternExtends AguaLArenaExtraConstructorFrame
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension
 AguaLArenaExprConstUpdate AguaLArenaExprConstObserved AguaLArenaExprConstExtension AguaLArenaConstKeyView AguaLFrontTripleExprStores AguaLFrontConstantSevenStores.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash AguaLArenaColumnPackedRelation
 AguaLArenaPackedInternModel AguaLArenaPackedInternExtends AguaLArenaExtraConstructorFrame
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension
 AguaLArenaExprConstUpdate AguaLArenaExprConstObserved AguaLArenaExprConstExtension AguaLArenaConstKeyView AguaLFrontTripleExprStores AguaLFrontConstantSevenStores.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaConstModelSevenStores.
Local Opaque U W packedInternModel.
Theorem const_model_seven_stores graph m final a b dd value:
 TripleExprStores graph m->ExprObserved graph m->ExtraConstructorFrame CConst 60 m final->U value<hmodulus->
 (let '(h,persistent,scratch):=packedInternModel word ExprKind(constructorSchema CConst)(a,b)dd(exprScratchOpen graph)
 (constRows(persistentExprs graph))(constRows(scratchExprs graph))in
 decode value=h /\PackedColumnStore word ExprKind(constructorSchema CConst)60(W 0)(fun x=>x)fnvPair final(exprScratchOpen graph)persistent scratch)->
 exists graph',TripleExprStores graph' final /\ExprObserved graph' final /\
 PackedColumnStore word ExprKind(constructorSchema CConst)60(W 0)(fun x=>x)fnvPair final(exprScratchOpen graph')
 (constRows(persistentExprs graph'))(constRows(scratchExprs graph')) /\
 ExprViewsExtend graph graph' /\physicalExprView final value=Some(NodeConst a b).
Proof.
 intros Stores Observed Frame Fit Post.
 pose proof(packed_intern_extends word ExprKind(constructorSchema CConst)(a,b)dd(exprScratchOpen graph)
 (constRows(persistentExprs graph))(constRows(scratchExprs graph)))as Extend.
 pose proof(packed_intern_key word ExprKind(constructorSchema CConst)(a,b)dd(exprScratchOpen graph)
 (constRows(persistentExprs graph))(constRows(scratchExprs graph)))as Key.
 destruct(packedInternModel word ExprKind(constructorSchema CConst)(a,b)dd(exprScratchOpen graph)
 (constRows(persistentExprs graph))(constRows(scratchExprs graph)))as[[handle persistent]scratch]eqn:Model.
 destruct Post as[Decoded After];destruct Extend as[EP ES].
 pose proof(const_update_observed graph m final persistent scratch Observed Frame(proj1 After))as AfterObserved.
 exists(exprConstUpdate graph persistent scratch);split;[exact(triple_stores_constant_update graph m final persistent scratch Frame Stores)|split;[exact AfterObserved|split;[exact After|split]]].
 - apply const_update_extends;assumption.
 - rewrite(expr_view_readback _ _ value AfterObserved);rewrite <-Decoded in Key.
   destruct(proj1 After)as[_[Open[P[S Rest]]]];destruct Key as[Found|[Active Found]].
   + apply(const_key_view(exprConstUpdate graph persistent scratch)final(W 0)(a,b)value);
     [reflexivity|exact Fit|exact P|exact Found|reflexivity].
   + apply(const_key_view(exprConstUpdate graph persistent scratch)final(W 1)(a,b)value);
     [reflexivity|exact Fit|exact S|exact Found|exact Active].
Qed.
End AguaLArenaConstModelSevenStores.
Print Assumptions AguaLArenaConstModelSevenStores.const_model_seven_stores.
