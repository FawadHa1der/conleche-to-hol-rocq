(** Complete actual intern_ls computes an observed list graph extension and
    the precise physical sequence behind its returned, source-guarded handle. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListReadback AguaLArenaUniverseListGraphFacts AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternModel AguaLArenaUniverseListInternInvoke AguaLArenaUniverseListInternExtends.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListReadback AguaLArenaUniverseListGraphFacts AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternModel AguaLArenaUniverseListInternInvoke AguaLArenaUniverseListInternExtends.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListCallObserved.
Local Opaque U W universeListInternModel.
Theorem universe_list_call_observed graph p fuel table name hashName findName matchName eqName pushName pb sb s o l values final:
 WordBases(constructorSchema CLevels)pb sb->
 UniverseListColumns(heap s)(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)->
 lookup p hashName=Some exactLitHash->lookup p eqName=Some exactLimbsEq->
 lookup p matchName=Some(exactUniverseListMatch eqName)->lookup p findName=Some(exactUniverseListFind matchName)->
 lookup p pushName=Some(completeUniverseListPush table)->lookup p name=Some(exactUniverseListIntern hashName findName pushName pb sb)->
 invoke p(exec p fuel)name[o;l]s=Ok(values,final)->U(hd(W 0)values)<hmodulus->
 locals final=locals s /\exists graph' value,values=[value] /\UniverseListsObserved graph'(heap final) /\
 UniverseListColumns(heap final)(universeListsOpen graph')(persistentUniverseLists graph')(scratchUniverseLists graph') /\
 UniverseListViewsExtend graph graph' /\physicalUniverseListView(heap final)value=Some(poolWords(heap s)o l).
Proof.
 intros Bases Store Hash Eq Match Find Push Lookup Run Fit.
 destruct(universe_list_intern_invoke p fuel table name hashName findName matchName eqName pushName pb sb s o l(universeListsOpen graph)
 (persistentUniverseLists graph)(scratchUniverseLists graph)values final Bases Store Hash Eq Match Find Push Lookup Run)
 as[Locals[value[Values Post]]].
 rewrite Values in Fit;cbn[hd]in Fit.
 pose proof(universe_list_intern_extends(poolWords(heap s)o l)(universeListParam table(heap s)o l)(universeListsOpen graph)
 (persistentUniverseLists graph)(scratchUniverseLists graph))as Extend.
 pose proof(universe_list_intern_key(poolWords(heap s)o l)(universeListParam table(heap s)o l)(universeListsOpen graph)
 (persistentUniverseLists graph)(scratchUniverseLists graph))as Key.
 destruct(universeListInternModel(poolWords(heap s)o l)(universeListParam table(heap s)o l)(universeListsOpen graph)
 (persistentUniverseLists graph)(scratchUniverseLists graph))as[[handle persistent]scratch]eqn:Model.
 destruct Post as[Decoded After];destruct Extend as[EP ES].
 set(afterGraph:=UniverseListGraph persistent scratch(universeListsOpen graph)).
 assert(Observed:UniverseListsObserved afterGraph(heap final)).
 { apply universe_list_store_observed;exact(proj1 After). }
 split;[exact Locals|];exists afterGraph,value;split;[exact Values|split;[exact Observed|split;[exact After|split]]].
 - apply universe_list_graph_extends;assumption.
 - rewrite(universe_list_view_readback _ _ value Observed);rewrite <-Decoded in Key.
   destruct After as[[_[Open[P[S Rest]]]]Columns];destruct Key as[Found|[Active Found]].
   + apply(universe_list_key_view afterGraph(heap final)(W 0)(poolWords(heap s)o l)value);
     [reflexivity|exact Fit|exact P|exact Found|reflexivity].
   + apply(universe_list_key_view afterGraph(heap final)(W 1)(poolWords(heap s)o l)value);
     [reflexivity|exact Fit|exact S|exact Found|exact Active].
Qed.
End AguaLArenaUniverseListCallObserved.
Print Assumptions AguaLArenaUniverseListCallObserved.universe_list_call_observed.
