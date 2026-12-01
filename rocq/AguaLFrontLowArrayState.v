(** Reserved-pin vector writes preserves all frontend source meanings
    and every already allocated declaration row. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL Frontend AguaLArenaMemory AguaLArenaNameLevelState AguaLArenaSchemas AguaLArenaPool
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontNameTableFrame AguaLFrontLevelTableFrame
 AguaLFrontNamePoolReadFrame AguaLFrontNonExprCallFrame AguaLFrontMixedSourceState AguaLFrontLowArrayFrame
 AguaLFrontParamPutRoom AguaLFrontInductiveWorkCode AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension.
Import X64Words AguaL AguaLArenaMemory AguaLArenaNameLevelState AguaLArenaSchemas AguaLArenaPool
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontNameTableFrame AguaLFrontLevelTableFrame
 AguaLFrontNamePoolReadFrame AguaLFrontNonExprCallFrame AguaLFrontMixedSourceState AguaLFrontLowArrayFrame
 AguaLFrontParamPutRoom AguaLFrontInductiveWorkCode AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLowArrayState.
Theorem low_array_source names levels lists graph persistent scratch m final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st->LowArrayFrame m final->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles st.
Proof.
 intros State Frame.
 pose proof State as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 pose proof(low_array_shared names levels m final Frame Shared)as Shared'.
 eapply mixed_source_state.
 - exact State.
 - apply nonexpr_plain_call;[exact Pool|apply low_array_nonexpr;exact Frame].
 - intros h value Read;exact Read.
 - intros h value datum Read;exact Read.
 - exact Shared'.
 - eapply name_pool_read_frame;[apply low_array_store;exact Frame|unfold poolTop;apply low_array_control;exact Frame|exact NameBounds].
 - eapply front_name_table_frame.
   + exact(state_names _ _ _ Shared).
   + exact(state_names _ _ _ Shared').
   + intros h value Read;exact Read.
   + apply low_array_table;try exact Frame;lia.
   + exact Names.
 - eapply front_level_table_names_frame.
   + exact(state_names _ _ _ Shared).
   + exact(state_names _ _ _ Shared').
   + intros h value Read;exact Read.
   + exact(state_levels _ _ _ Shared').
   + apply low_array_table;try exact Frame;lia.
   + exact Levels.
 - reflexivity.
Qed.
Theorem low_array_parameters m final:LowArrayFrame m final->ParamReady m->ParamReady final.
Proof.
 intros Frame Ready;unfold ParamReady,ParamSmall in *;unfold readWord in *;
 rewrite(Frame(tier0 68))by(cbn[arr tier0];lia);exact Ready.
Qed.
Theorem low_array_work m final slot:(slot<128)%nat->LowArrayFrame m final->WorkSmall m slot->WorkSmall final slot.
Proof. intros Low Frame Small;unfold WorkSmall in *;rewrite(Frame(tier0 slot))by exact Low;exact Small. Qed.
Theorem low_array_declarations names levels lists graph persistent scratch m final handles nameHandles levelHandles st declarations:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st->LowArrayFrame m final->
 ParamReady m->FullDeclarationArena levels m declarations->FullDeclarationArena levels final declarations.
Proof.
 intros Before Frame Ready Arena.
 eapply(full_declaration_mixed_arena names names levels levels lists lists graph graph persistent persistent scratch scratch
 m final handles handles nameHandles nameHandles levelHandles levelHandles st st declarations).
 - exact Before.
 - exact(low_array_source names levels lists graph persistent scratch m final handles nameHandles levelHandles st Before Frame).
 - cbv[NameViewsExtend];intros;assumption.
 - cbv[LevelViewsExtend];intros;assumption.
 - cbv[UniverseListViewsExtend];intros;assumption.
 - cbv[ExprViewsExtend];intros;assumption.
 - apply Frame;cbn[arr tier0];lia.
 - apply Frame;cbn[arr tier0];lia.
 - exact Ready.
 - exact Arena.
Qed.
End AguaLFrontLowArrayState.
Print Assumptions AguaLFrontLowArrayState.low_array_declarations.
