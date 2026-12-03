(** Actual intern_ls preserves the shared name/level and expression graphs,
    extends the observed universe-list graph, and leaves the pool and EREC
    unchanged. No bound or decoder assumption on its returned handle is used. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaNameLevelState
 AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListInternModel
 AguaLArenaUniverseListInternExtends AguaLArenaUniverseListGraphFacts
 AguaLArenaExprObservation AguaLFrontUniverseListMemoryFrame
 AguaLFrontUniverseListStateFrame AguaLFrontConstantPrefixFrame
 AguaCheckerSourceProgram AguaCheckerSourceData
 AguaCheckerFrontUniverseListIntern AguaCheckerFrontUniverseListArena.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaNameLevelState
 AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListInternModel
 AguaLArenaUniverseListInternExtends AguaLArenaUniverseListGraphFacts
 AguaLArenaExprObservation AguaLFrontUniverseListMemoryFrame
 AguaLFrontUniverseListStateFrame AguaLFrontConstantPrefixFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInternLsPreservation.
Local Opaque U W universeListInternModel.

Theorem graph_extension graph fuel s offset length values final:
 UniverseListColumns(heap s)(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[offset;length]s=Ok(values,final)->
 locals final=locals s /\exists graph' value,values=[value] /\
 UniverseListsObserved graph'(heap final) /\
 UniverseListColumns(heap final)(universeListsOpen graph')(persistentUniverseLists graph')(scratchUniverseLists graph') /\
 UniverseListViewsExtend graph graph'.
Proof.
 intros Store Run.
 destruct(checker_intern_ls_storage fuel s offset length(universeListsOpen graph)
  (persistentUniverseLists graph)(scratchUniverseLists graph)values final Store Run)
 as[Locals[value[Values Post]]].
 pose proof(universe_list_intern_extends(poolWords(heap s)offset length)
  (universeListParam AguaCheckerSourceData0000(heap s)offset length)(universeListsOpen graph)
  (persistentUniverseLists graph)(scratchUniverseLists graph))as Extend.
 destruct(universeListInternModel(poolWords(heap s)offset length)
  (universeListParam AguaCheckerSourceData0000(heap s)offset length)(universeListsOpen graph)
  (persistentUniverseLists graph)(scratchUniverseLists graph))as[[handle persistent]scratch]eqn:Model.
 destruct Post as[Decoded After];destruct Extend as[EP ES].
 set(afterGraph:=UniverseListGraph persistent scratch(universeListsOpen graph)).
 split;[exact Locals|];exists afterGraph,value;split;[exact Values|split].
 - apply universe_list_store_observed;exact(proj1 After).
 - split;[exact After|apply universe_list_graph_extends;assumption].
Qed.

Theorem loaded names levels expressions lists fuel s offset length values final:
 PoolOK(heap s)->NameLevelState names levels(heap s)->ExprObserved expressions(heap s)->
 UniverseListColumns(heap s)(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[offset;length]s=Ok(values,final)->
 PoolOK(heap final) /\NameLevelState names levels(heap final) /\ExprObserved expressions(heap final) /\
 poolTop(heap final)=poolTop(heap s) /\
 (forall address,poolRead(heap final)address=poolRead(heap s)address) /\
 words(heap final)(tier0 136)=words(heap s)(tier0 136) /\
 locals final=locals s /\exists lists' value,values=[value] /\
 UniverseListsObserved lists'(heap final) /\
 UniverseListColumns(heap final)(universeListsOpen lists')(persistentUniverseLists lists')(scratchUniverseLists lists') /\
 UniverseListViewsExtend lists lists'.
Proof.
 intros Pool Names Exprs Store Run.
 pose proof(checker_intern_ls_constructor_frame fuel s offset length values final Run)as Frame.
 split.
 - eapply universe_list_storage_pool;
   [exact(checker_universe_list_storage_frame fuel "intern_ls"[offset;length]s values final eq_refl Run)|exact Pool].
 - split;[eapply universe_list_extra_name_level_state;eassumption|].
   split;[eapply universe_list_expr_observed;eassumption|].
   split;[eapply universe_list_extra_top;exact Frame|].
   split;[apply extra_pool_read with(c:=CLevels)(col:=58%nat);[discriminate|exact Frame]|].
   split;[apply(extra_arrays _ _ _ _ Frame);discriminate|].
   exact(graph_extension lists fuel s offset length values final Store Run).
Qed.
End AguaLInternLsPreservation.
Print Assumptions AguaLInternLsPreservation.graph_extension.
Print Assumptions AguaLInternLsPreservation.loaded.
