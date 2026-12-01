(** Unrelated high control metadata preserves all frontend source meanings
    and every already allocated declaration row. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL Frontend AguaLArenaMemory AguaLArenaNameLevelState AguaLArenaSchemas AguaLArenaPool
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontNameTableFrame AguaLFrontLevelTableFrame
 AguaLFrontNamePoolReadFrame AguaLFrontNonExprCallFrame AguaLFrontMixedSourceState AguaLFrontHighControlFrame
 AguaLFrontParamPutRoom AguaLFrontInductiveWorkCode AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension.
Import X64Words AguaL AguaLArenaMemory AguaLArenaNameLevelState AguaLArenaSchemas AguaLArenaPool
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontNameTableFrame AguaLFrontLevelTableFrame
 AguaLFrontNamePoolReadFrame AguaLFrontNonExprCallFrame AguaLFrontMixedSourceState AguaLFrontHighControlFrame
 AguaLFrontParamPutRoom AguaLFrontInductiveWorkCode AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHighControlState.
Theorem high_control_source names levels lists graph persistent scratch m final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st->HighControlFrame m final->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles st.
Proof.
 intros State Frame.
 pose proof State as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 pose proof(high_control_shared names levels m final Frame Shared)as Shared'.
 eapply mixed_source_state.
 - exact State.
 - apply nonexpr_plain_call;[exact Pool|apply high_control_nonexpr;exact Frame].
 - intros h value Read;exact Read.
 - intros h value datum Read;exact Read.
 - exact Shared'.
 - eapply name_pool_read_frame;[apply high_control_store;exact Frame|unfold poolTop;apply(high_control_low _ _ Frame);vm_compute;reflexivity|exact NameBounds].
 - eapply front_name_table_frame.
   + exact(state_names _ _ _ Shared).
   + exact(state_names _ _ _ Shared').
   + intros h value Read;exact Read.
   + apply high_control_table;try exact Frame;try discriminate;vm_compute;reflexivity.
   + exact Names.
 - eapply front_level_table_names_frame.
   + exact(state_names _ _ _ Shared).
   + exact(state_names _ _ _ Shared').
   + intros h value Read;exact Read.
   + exact(state_levels _ _ _ Shared').
   + apply high_control_table;try exact Frame;try discriminate;vm_compute;reflexivity.
   + exact Levels.
 - reflexivity.
Qed.
Theorem high_control_parameters m final:HighControlFrame m final->ParamReady m->ParamReady final.
Proof.
 intros Frame Ready;unfold ParamReady,ParamSmall in *;unfold readWord in *;
 rewrite(high_control_arrays _ _ Frame(tier0 68))by discriminate;exact Ready.
Qed.
Theorem high_control_work m final slot:HighControlFrame m final->WorkSmall m slot->WorkSmall final slot.
Proof. intros Frame Small;unfold WorkSmall in *;rewrite(high_control_sizes _ _ Frame);exact Small. Qed.
Theorem high_control_declarations names levels lists graph persistent scratch m final handles nameHandles levelHandles st declarations:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st->HighControlFrame m final->
 ParamReady m->FullDeclarationArena levels m declarations->FullDeclarationArena levels final declarations.
Proof.
 intros Before Frame Ready Arena.
 eapply(full_declaration_mixed_arena names names levels levels lists lists graph graph persistent persistent scratch scratch
 m final handles handles nameHandles nameHandles levelHandles levelHandles st st declarations).
 - exact Before.
 - exact(high_control_source names levels lists graph persistent scratch m final handles nameHandles levelHandles st Before Frame).
 - cbv[NameViewsExtend];intros;assumption.
 - cbv[LevelViewsExtend];intros;assumption.
 - cbv[UniverseListViewsExtend];intros;assumption.
 - cbv[ExprViewsExtend];intros;assumption.
 - apply(high_control_arrays _ _ Frame);discriminate.
 - apply(high_control_arrays _ _ Frame);discriminate.
 - exact Ready.
 - exact Arena.
Qed.
End AguaLFrontHighControlState.
Print Assumptions AguaLFrontHighControlState.high_control_declarations.
