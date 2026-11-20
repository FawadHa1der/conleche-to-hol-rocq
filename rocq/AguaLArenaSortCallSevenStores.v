(** Real sort interning establishes its physical constructor view, preserves
    all old expression views and retains the actual derived metadata store. *)
From ConLeche Require Import AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontSevenStoreUpdates AguaLFrontSevenStoreUpdates AguaLArenaSortStoreFrames.
Import AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontSevenStoreUpdates AguaLFrontSevenStoreUpdates AguaLArenaSortStoreFrames.
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode
 AguaLArenaLevelColumnPushInvoke AguaLArenaSortInternCode AguaLArenaSortInternCorrect AguaLArenaSortInternModel AguaLArenaSortInternExtends
 AguaLArenaSortCallProtected AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation
 AguaLArenaExprPhysicalReadback AguaLArenaExprSortUpdate AguaLArenaExprSortObserved AguaLArenaExprBvarExtension AguaLArenaExprSortExtension AguaLArenaSortKeyView.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode
 AguaLArenaLevelColumnPushInvoke AguaLArenaSortInternCode AguaLArenaSortInternCorrect AguaLArenaSortInternModel AguaLArenaSortInternExtends
 AguaLArenaSortCallProtected AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation
 AguaLArenaExprPhysicalReadback AguaLArenaExprSortUpdate AguaLArenaExprSortObserved AguaLArenaExprBvarExtension AguaLArenaExprSortExtension AguaLArenaSortKeyView.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSortCallSevenStores.
Theorem sort_call_seven_stores graph table p fuel name findName pushName s key values final:
 ExprObserved graph(heap s)->
 TripleExprStores graph(heap s)->
 lookup p findName=Some(exactKeyedFind 17 1)->
 lookup p pushName=Some(completeLevelColumnPush(constructorSchema CSort)59 table)->
 lookup p name=Some(exactSortIntern findName pushName(W 134217728)(W 2281701376))->
 invoke p(exec p fuel)name[key]s=Ok(values,final)->U(hd(W 0)values)<hmodulus->
 locals final=locals s /\ exists graph' value,values=[value] /\ ExprObserved graph'(heap final) /\
 TripleExprStores graph'(heap final) /\
 ExprViewsExtend graph graph' /\ physicalExprView(heap final)value=Some(NodeSort key).
Proof.
 intros Observed Stores Find Push Lookup Run Fit.
 pose proof(seven_sorts _ _ Stores)as Store;unfold SortStore in Store.
 pose proof(proj2(sort_call_protected p fuel table name findName pushName(W 134217728)(W 2281701376)s key
 (exprScratchOpen graph)(sortRows(persistentExprs graph))(sortRows(scratchExprs graph))values final(proj1 Store)Find Push Lookup Run))as Frame.
 destruct(sort_intern_correct ExprKind(constructorSchema CSort)59 table p fuel name findName pushName(W 134217728)(W 2281701376)
 s key values final(exprScratchOpen graph)(sortRows(persistentExprs graph))(sortRows(scratchExprs graph))
 (constructor_schema_wf CSort)eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(split;reflexivity)Store Find Push Lookup Run)
 as[Locals[value[Values Post]]].
 rewrite Values in Fit;cbn[hd]in Fit.
 pose proof(sort_intern_extends ExprKind(constructorSchema CSort)key(levelHasParam table(heap s)key)(exprScratchOpen graph)
 (sortRows(persistentExprs graph))(sortRows(scratchExprs graph)))as Extend.
 pose proof(sort_intern_key ExprKind(constructorSchema CSort)key(levelHasParam table(heap s)key)(exprScratchOpen graph)
 (sortRows(persistentExprs graph))(sortRows(scratchExprs graph)))as Key.
 destruct(sortInternModel ExprKind(constructorSchema CSort)key(levelHasParam table(heap s)key)(exprScratchOpen graph)
 (sortRows(persistentExprs graph))(sortRows(scratchExprs graph)))as[[handle persistent]scratch]eqn:Model.
 destruct Post as[Decoded After];destruct Extend as[EP ES].
 pose proof(sort_update_observed graph(heap s)(heap final)persistent scratch Observed Frame(proj1 After))as AfterObserved.
 split;[exact Locals|];exists(exprSortUpdate graph persistent scratch),value;split;[exact Values|];split;[exact AfterObserved|];split;[eapply seven_stores_sort;[exact Stores|exact Frame|exact After]|];split.
 - apply sort_update_extends;assumption.
 - rewrite(expr_view_readback _ _ value AfterObserved);rewrite <-Decoded in Key.
   destruct(proj1 After)as[_[Open[P[S Rest]]]];destruct Key as[Found|[Active Found]].
   + apply(sort_key_view(exprSortUpdate graph persistent scratch)(heap final)(W 0)key value);
     [reflexivity|exact Fit|exact P|exact Found|reflexivity].
   + apply(sort_key_view(exprSortUpdate graph persistent scratch)(heap final)(W 1)key value);
     [reflexivity|exact Fit|exact S|exact Found|exact Active].
Qed.
End AguaLArenaSortCallSevenStores.
Print Assumptions AguaLArenaSortCallSevenStores.sort_call_seven_stores.
