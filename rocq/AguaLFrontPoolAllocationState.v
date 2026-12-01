(** A successful pool append transports every existing frontend meaning and
    every declaration row through the actual old-prefix preservation frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBounded
 AguaLArenaNameLevelState AguaLArenaStoreReadFrame AguaLFrontTableFrame AguaLFrontStringWriteFrame AguaLFrontStringStateFrame
 AguaLFrontStringLevelFrame AguaLFrontSourceStringTables AguaLFrontNonExprFrame AguaLFrontNonExprCallFrame
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontMixedSourceState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed AguaLFrontInductiveWorkCode
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBounded
 AguaLArenaNameLevelState AguaLArenaStoreReadFrame AguaLFrontTableFrame AguaLFrontStringWriteFrame AguaLFrontStringStateFrame
 AguaLFrontStringLevelFrame AguaLFrontSourceStringTables AguaLFrontNonExprFrame AguaLFrontNonExprCallFrame
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontMixedSourceState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed AguaLFrontInductiveWorkCode
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPoolAllocationState.
Theorem pool_allocation_call_frame m final:
 StringWriteFrame m final->PoolPrefixAgree m final(poolTop m)->U(poolTop m)<=U(poolTop final)->PoolOK final->
 NonExprCallFrame m final.
Proof.
 intros Frame Prefix Top Pool;exists final;split;[exact Frame|split;[exact Prefix|split;[exact Top|split;[exact Pool|]]]].
 constructor.
 - intros c Which;constructor;intros;try reflexivity;split;reflexivity.
 - reflexivity.
 - reflexivity.
 - apply front_table_frame_refl.
Qed.
Theorem pool_allocation_source names levels lists graph persistent scratch m final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st->
 StringWriteFrame m final->PoolPrefixAgree m final(poolTop m)->U(poolTop m)<=U(poolTop final)->PoolOK final->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles st.
Proof.
 intros State Frame Prefix Top Pool.
 pose proof State as[[Shared PoolBefore NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 destruct(string_source_tables names levels m final nameHandles(st_names st)levelHandles(st_levels st)
 Frame Prefix NameBounds Shared Names Levels)as[SharedAfter[NamesAfter LevelsAfter]].
 eapply mixed_source_state.
 - exact State.
 - exact(pool_allocation_call_frame m final Frame Prefix Top Pool).
 - intros h value Read;exact Read.
 - intros h value datum Read;exact Read.
 - exact SharedAfter.
 - exact(string_write_pool_bounded m final Frame Top NameBounds).
 - exact NamesAfter.
 - exact LevelsAfter.
 - reflexivity.
Qed.
Theorem pool_allocation_parameters m final:StringWriteFrame m final->ParamReady m->ParamReady final.
Proof.
 intros Frame Ready;unfold ParamReady,ParamSmall in *;unfold readWord in *;
 rewrite(string_frame_arrays _ _ Frame(tier0 68))by discriminate;exact Ready.
Qed.
Theorem pool_allocation_work m final slot:StringWriteFrame m final->WorkSmall m slot->WorkSmall final slot.
Proof. intros Frame Small;unfold WorkSmall in *;rewrite(string_frame_sizes _ _ Frame);exact Small. Qed.
Theorem pool_allocation_declarations names levels lists graph persistent scratch m final handles nameHandles levelHandles st declarations:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st->
 StringWriteFrame m final->PoolPrefixAgree m final(poolTop m)->U(poolTop m)<=U(poolTop final)->PoolOK final->
 ParamReady m->FullDeclarationArena levels m declarations->FullDeclarationArena levels final declarations.
Proof.
 intros Before Frame Prefix Top Pool Ready Arena.
 eapply(full_declaration_mixed_arena names names levels levels lists lists graph graph persistent persistent scratch scratch
 m final handles handles nameHandles nameHandles levelHandles levelHandles st st declarations).
 - exact Before.
 - exact(pool_allocation_source names levels lists graph persistent scratch m final handles nameHandles levelHandles st Before Frame Prefix Top Pool).
 - cbv[NameViewsExtend];intros;assumption.
 - cbv[LevelViewsExtend];intros;assumption.
 - cbv[UniverseListViewsExtend];intros;assumption.
 - cbv[ExprViewsExtend];intros;assumption.
 - apply(string_frame_arrays _ _ Frame);discriminate.
 - apply(string_frame_arrays _ _ Frame);discriminate.
 - exact Ready.
 - exact Arena.
Qed.
End AguaLFrontPoolAllocationState.
Print Assumptions AguaLFrontPoolAllocationState.pool_allocation_declarations.
