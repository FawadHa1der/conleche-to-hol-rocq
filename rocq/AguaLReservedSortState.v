(** Restore complete constant/literal graph meanings after actual sort
    allocation, using their unchanged physical stores rather than graph shape. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaNameLevelState AguaLArenaExtraConstructorFrame AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLArenaExprLiteralUpdate AguaLArenaLiteralRawProjection AguaLArenaUniverseListRelation
 AguaLFrontSortMemoryFrame AguaLFrontTableFrame AguaLFrontNameTableFrame AguaLFrontLevelTableFrame
 AguaLFrontFullMemoryExprFrame AguaLFrontSevenAuxiliaryFrame AguaLFrontSevenAuxiliaryResources
 AguaLFrontConstantRestore AguaLFrontLiteralRestore AguaLFrontLiteralReadFrame AguaLFrontTripleExprStores
 AguaLFrontEightSourceState AguaLFrontTenSourceState.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaNameLevelState AguaLArenaExtraConstructorFrame AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLArenaExprLiteralUpdate AguaLArenaLiteralRawProjection AguaLArenaUniverseListRelation
 AguaLFrontSortMemoryFrame AguaLFrontTableFrame AguaLFrontNameTableFrame AguaLFrontLevelTableFrame
 AguaLFrontFullMemoryExprFrame AguaLFrontSevenAuxiliaryFrame AguaLFrontSevenAuxiliaryResources
 AguaLFrontConstantRestore AguaLFrontLiteralRestore AguaLFrontLiteralReadFrame AguaLFrontTripleExprStores
 AguaLFrontEightSourceState AguaLFrontTenSourceState.
Unset Implicit Arguments.
Module AguaLReservedSortState.
Theorem reserved_sort_name_table m final:ExtraConstructorFrame CSort 59 m final->
 FrontTableFrame 64(W 70)(MemoSchema 72(W 64))m final.
Proof.
 intro Frame;constructor.
 - apply(extra_arrays _ _ _ _ Frame);discriminate.
 - apply(extra_control _ _ _ _ Frame);discriminate.
 - split;[apply(extra_arrays _ _ _ _ Frame);discriminate|split].
   + apply(extra_control _ _ _ _ Frame);discriminate.
   + exact(extra_control_size _ _ _ _ Frame).
Qed.
Theorem reserved_sort_level_table m final:ExtraConstructorFrame CSort 59 m final->
 FrontTableFrame 65(W 71)(MemoSchema 73(W 66))m final.
Proof.
 intro Frame;constructor.
 - apply(extra_arrays _ _ _ _ Frame);discriminate.
 - apply(extra_control _ _ _ _ Frame);discriminate.
 - split;[apply(extra_arrays _ _ _ _ Frame);discriminate|split].
   + apply(extra_control _ _ _ _ Frame);discriminate.
   + exact(extra_control_size _ _ _ _ Frame).
Qed.
Theorem reserved_sort_ten_state names levels lists graph built persistent scratch m final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st->
 ExtraConstructorFrame CSort 59 m final->ExprObserved built final->TripleExprStores built final->ExprViewsExtend graph built->
 exists graph',ExprViewsExtend graph graph'/\TenSourceState names levels lists graph' persistent scratch final handles nameHandles levelHandles st.
Proof.
 intros[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts ExprIds LevelIds NameIds]Literals]
 Frame BuiltObserved BuiltStores BuiltViews.
 pose proof(seven_store_auxiliary AuxSort m final Frame)as Auxiliary.
 pose proof(sort_extra_name_level_state names levels m final Frame Shared)as SharedAfter.
 pose proof(auxiliary_list_columns m final _ _ _ Auxiliary Lists)as ListsAfter.
 destruct(restore_constant_stores graph built final BuiltObserved BuiltStores(auxiliary_constants graph m final Auxiliary Consts))
 as(ConstObserved & ConstStores & ConstStore & ConstViews).
 destruct(restore_literal_stores graph(restoreConstantGraph graph built)final persistent scratch ConstObserved ConstStores ConstStore
 (auxiliary_literal_graph graph m final persistent scratch Auxiliary Literals))
 as(LitObserved & LitStores & LitConsts & LitStore & LitViews).
 set(restored:=exprLiteralUpdate(restoreConstantGraph graph built)(literalProjectedRows persistent)(literalProjectedRows scratch))in *.
 assert(Views:ExprViewsExtend graph restored)by(intros h node Old;apply LitViews,ConstViews,BuiltViews;exact Old).
 exists restored;split;[exact Views|constructor;[constructor|exact LitStore]].
 - exact SharedAfter.
 - exact(auxiliary_pool m final Auxiliary Pool).
 - exact(auxiliary_names m final Auxiliary NameBounds).
 - exact(auxiliary_literals m final Auxiliary LitBounds).
 - exact(auxiliary_list_bounds m final Auxiliary ListBounds).
 - exact ListsAfter.
 - exact LitObserved.
 - exact LitStores.
 - exact LitConsts.
 - exact(full_memory_expr_table_frame names levels lists lists graph restored m final handles(st_exprs st)
   (state_names _ _ _ Shared)(state_names _ _ _ SharedAfter)
   (universe_list_store_observed lists m(proj1 Lists))(universe_list_store_observed lists final(proj1 ListsAfter))
   (fun _ _ Old=>Old)Views(sort_extra_expr_table m final Frame)ExprIds).
 - exact(front_level_table_names_frame names names levels m final levelHandles(st_levels st)(state_names _ _ _ Shared)(state_names _ _ _ SharedAfter)
   (fun _ _ Old=>Old)(state_levels _ _ _ SharedAfter)(reserved_sort_level_table m final Frame)LevelIds).
 - exact(front_name_table_frame names names m final nameHandles(st_names st)(state_names _ _ _ Shared)(state_names _ _ _ SharedAfter)
   (fun _ _ Old=>Old)(reserved_sort_name_table m final Frame)NameIds).
Qed.
End AguaLReservedSortState.
Print Assumptions AguaLReservedSortState.reserved_sort_ten_state.
