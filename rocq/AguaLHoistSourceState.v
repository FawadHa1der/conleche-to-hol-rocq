(** Hoist memo and workspace writes preserve all frontend source meanings
    and every already allocated declaration row. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL Frontend AguaLArenaMemory AguaLArenaNameLevelState AguaLArenaSchemas AguaLArenaPool
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontNameTableFrame AguaLFrontLevelTableFrame
 AguaLFrontNamePoolReadFrame AguaLFrontNonExprCallFrame AguaLFrontMixedSourceState AguaLHoistFrame
 AguaLFrontParamPutRoom AguaLFrontInductiveWorkCode AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension.
Import X64Words AguaL AguaLArenaMemory AguaLArenaNameLevelState AguaLArenaSchemas AguaLArenaPool
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontNameTableFrame AguaLFrontLevelTableFrame
 AguaLFrontNamePoolReadFrame AguaLFrontNonExprCallFrame AguaLFrontMixedSourceState AguaLHoistFrame
 AguaLFrontParamPutRoom AguaLFrontInductiveWorkCode AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistSourceState.
Theorem hoist_source names levels lists graph persistent scratch m final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st->HoistFrame m final->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles st.
Proof.
 intros State Frame.
 pose proof State as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 pose proof(AguaLHoistFrame.shared names levels m final Frame Shared)as Shared'.
 eapply mixed_source_state.
 - exact State.
 - apply nonexpr_plain_call;[exact Pool|apply AguaLHoistFrame.nonexpr;exact Frame].
 - intros h value Read;exact Read.
 - intros h value datum Read;exact Read.
 - exact Shared'.
 - eapply name_pool_read_frame;[apply AguaLHoistFrame.store;exact Frame|unfold poolTop;apply(hoist_frame_low _ _ Frame);vm_compute;reflexivity|exact NameBounds].
 - eapply front_name_table_frame.
   + exact(state_names _ _ _ Shared).
   + exact(state_names _ _ _ Shared').
   + intros h value Read;exact Read.
   + apply AguaLHoistFrame.table;try exact Frame;try discriminate;try lia;vm_compute;reflexivity.
   + exact Names.
 - eapply front_level_table_names_frame.
   + exact(state_names _ _ _ Shared).
   + exact(state_names _ _ _ Shared').
   + intros h value Read;exact Read.
   + exact(state_levels _ _ _ Shared').
   + apply AguaLHoistFrame.table;try exact Frame;try discriminate;try lia;vm_compute;reflexivity.
   + exact Levels.
 - reflexivity.
Qed.
Theorem hoist_parameters m final:HoistFrame m final->ParamReady m->ParamReady final.
Proof.
 intros Frame Ready;unfold ParamReady,ParamSmall in *;unfold readWord in *;
 rewrite(hoist_frame_arrays _ _ Frame(tier0 68))by (cbn[arr tier0];lia || discriminate);exact Ready.
Qed.
Theorem hoist_work m final slot:HoistFrame m final->WorkSmall m slot->WorkSmall final slot.
Proof. intros Frame Small;unfold WorkSmall in *;rewrite(hoist_frame_sizes _ _ Frame);exact Small. Qed.
Theorem hoist_declarations names levels lists graph persistent scratch m final handles nameHandles levelHandles st declarations:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st->HoistFrame m final->
 ParamReady m->FullDeclarationArena levels m declarations->FullDeclarationArena levels final declarations.
Proof.
 intros Before Frame Ready Arena.
 eapply(full_declaration_mixed_arena names names levels levels lists lists graph graph persistent persistent scratch scratch
 m final handles handles nameHandles nameHandles levelHandles levelHandles st st declarations).
 - exact Before.
 - exact(hoist_source names levels lists graph persistent scratch m final handles nameHandles levelHandles st Before Frame).
 - cbv[NameViewsExtend];intros;assumption.
 - cbv[LevelViewsExtend];intros;assumption.
 - cbv[UniverseListViewsExtend];intros;assumption.
 - cbv[ExprViewsExtend];intros;assumption.
 - apply(hoist_frame_arrays _ _ Frame);[cbn[arr tier0];lia|discriminate].
 - apply(hoist_frame_arrays _ _ Frame);[cbn[arr tier0];lia|discriminate].
 - exact Ready.
 - exact Arena.
Qed.
End AguaLHoistSourceState.
Print Assumptions AguaLHoistSourceState.hoist_declarations.
