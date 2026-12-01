(** Interning the reserved empty universe list preserves the complete frontend
    state, including existing expression/literal stores and source ID maps. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaNameLevelState AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLArenaReadFrameStores
 AguaLArenaExprGraph AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout AguaLArenaSortStoreFrames AguaLMetadataTripleReadFrame
 AguaLArenaPool AguaLArenaUniverseListGraph AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListPoolBounded AguaLArenaLiteralGraphStore
 AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontLiteralReadFrame AguaLFrontConstantPrefixFrame
 AguaLFrontUniverseListMemoryFrame AguaLFrontUniverseListStateFrame AguaLFrontConstantLiteralFrame
 AguaLFrontFullMemoryExprFrame AguaLFrontEightSourceState AguaLFrontTenSourceState.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaNameLevelState AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLArenaReadFrameStores
 AguaLArenaExprGraph AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout AguaLArenaSortStoreFrames AguaLMetadataTripleReadFrame
 AguaLArenaPool AguaLArenaUniverseListGraph AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListPoolBounded AguaLArenaLiteralGraphStore
 AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontLiteralReadFrame AguaLFrontConstantPrefixFrame
 AguaLFrontUniverseListMemoryFrame AguaLFrontUniverseListStateFrame AguaLFrontConstantLiteralFrame
 AguaLFrontFullMemoryExprFrame AguaLFrontEightSourceState AguaLFrontTenSourceState.
Unset Implicit Arguments.
Module AguaLReservedListState.
Theorem reserved_list_triple_stores graph m final:
 ExtraConstructorFrame CLevels 58 m final->TripleExprStores graph m->TripleExprStores graph final.
Proof.
 intros Frame[[Bvar Sort Packed]Triples];constructor;[constructor|].
 - unfold BvarExprStore in *;apply read_framed_word_store with(m:=m).
   + apply extra_store_read_frame with(c:=CLevels)(col:=58%nat);try discriminate;exact Frame.
   + exact Bvar.
 - unfold SortStore in *;apply read_framed_word_column with(m:=m).
   + apply extra_store_read_frame with(c:=CLevels)(col:=58%nat);try discriminate;exact Frame.
   + intro t;apply(extra_arrays _ _ _ _ Frame);try discriminate;intro Same;apply(f_equal arr)in Same;discriminate.
   + exact Sort.
 - intro kind;unfold PackedExprStore in *;apply read_framed_packed_store with(m:=m).
   + apply extra_store_read_frame with(c:=CLevels)(col:=58%nat);try exact Frame;destruct kind;discriminate.
   + exact(Packed kind).
 - intro kind;unfold TripleExprStore in *;apply read_framed_triple_store with(m:=m).
   + apply extra_store_read_frame with(c:=CLevels)(col:=58%nat);try exact Frame;destruct kind;discriminate.
   + exact(Triples kind).
Qed.
Theorem reserved_list_literal_graph graph m final persistent scratch:
 ExtraConstructorFrame CLevels 58 m final->LiteralGraphStore graph m persistent scratch->LiteralGraphStore graph final persistent scratch.
Proof.
 intros Frame[Store VP VS PP PS];constructor;try assumption.
 exact(extra_literal_store CLevels 58 m final _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Store).
Qed.
Theorem reserved_list_ten_state names levels lists lists' graph persistent scratch m final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st->
 ExtraConstructorFrame CLevels 58 m final->PoolOK final->UniverseListPoolBounded final->
 UniverseListColumns final(universeListsOpen lists')(persistentUniverseLists lists')(scratchUniverseLists lists')->
 UniverseListViewsExtend lists lists'->
 TenSourceState names levels lists' graph persistent scratch final handles nameHandles levelHandles st.
Proof.
 intros[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts ExprIds LevelIds NameIds]Literals]
 Frame PoolAfter BoundsAfter ListsAfter Views.
 pose proof(universe_list_extra_name_level_state names levels m final Frame Shared)as SharedAfter.
 constructor;[constructor|].
 - exact SharedAfter.
 - exact PoolAfter.
 - exact(universe_list_extra_name_bounded m final Frame NameBounds).
 - exact(universe_list_literal_bound m final Frame LitBounds).
 - exact BoundsAfter.
 - exact ListsAfter.
 - exact(universe_list_expr_observed graph m final Frame Observed).
 - exact(reserved_list_triple_stores graph m final Frame Stores).
 - exact(universe_list_const_store graph m final Frame Consts).
 - exact(full_memory_expr_table_frame names levels lists lists' graph graph m final handles(st_exprs st)
   (state_names _ _ _ Shared)(state_names _ _ _ SharedAfter)
   (universe_list_store_observed lists m(proj1 Lists))(universe_list_store_observed lists' final(proj1 ListsAfter))
   Views(fun _ _ Old=>Old)(universe_list_extra_expr_table m final Frame)ExprIds).
 - exact(universe_list_level_table_frame names levels m final levelHandles(st_levels st)Frame Shared LevelIds).
 - exact(universe_list_name_table_frame names levels m final nameHandles(st_names st)Frame Shared NameIds).
 - exact(reserved_list_literal_graph graph m final persistent scratch Frame Literals).
Qed.
End AguaLReservedListState.
Print Assumptions AguaLReservedListState.reserved_list_ten_state.
