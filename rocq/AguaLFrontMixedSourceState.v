(** The full expression/source invariant is stable under actual name and level
    updates, once their exact shared arena and source-table meanings are known. *)
From ConLeche Require Import Frontend AguaLArenaNameLevelState AguaLArenaNamePoolBounded AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension
 AguaLArenaUniverseListRelation AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontEightSourceState AguaLFrontTenSourceState
 AguaLFrontNonExprCallFrame AguaLFrontMixedMemoryExprFrame.
Import AguaLArenaNameLevelState AguaLArenaNamePoolBounded AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension
 AguaLArenaUniverseListRelation AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontEightSourceState AguaLFrontTenSourceState
 AguaLFrontNonExprCallFrame AguaLFrontMixedMemoryExprFrame.
Unset Implicit Arguments.
Module AguaLFrontMixedSourceState.
Theorem mixed_source_state names names' levels levels' lists graph persistent scratch m final handles nameHandles nameHandles' levelHandles levelHandles' st st':
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st->
 NonExprCallFrame m final->NameViewsExtend names names'->LevelViewsExtend levels levels'->
 NameLevelState names' levels' final->NamePoolBounded final->
 FrontNameTable final nameHandles'(st_names st')->FrontLevelTable levels' final levelHandles'(st_levels st')->
 st_exprs st'=st_exprs st->TenSourceState names' levels' lists graph persistent scratch final handles nameHandles' levelHandles' st'.
Proof.
 intros[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals]
 Frame NameViews LevelViews Shared' Bounds' Names' Levels' ExprsEqual.
 pose proof(nonexpr_call_lists lists m final Frame ListBounds Lists)as Lists'.
 constructor;[constructor;try assumption|exact(nonexpr_call_literal_graph graph m final persistent scratch Frame LitBounds Literals)].
 - exact(nonexpr_call_pool m final Frame).
 - exact(nonexpr_call_literals m final Frame LitBounds).
 - exact(nonexpr_call_list_bounds m final Frame ListBounds).
 - exact(nonexpr_call_observed graph m final Frame LitBounds Observed).
 - exact(nonexpr_call_triples graph m final Frame Stores).
 - exact(nonexpr_call_constants graph m final Frame Consts).
 - rewrite ExprsEqual;exact(mixed_memory_expr_table names names' levels levels' lists lists graph graph m final handles(st_exprs st)
 (state_names _ _ _ Shared)(state_names _ _ _ Shared')NameViews LevelViews
 (universe_list_store_observed lists m(proj1 Lists))(universe_list_store_observed lists final(proj1 Lists'))
 (fun _ _ H=>H)(fun _ _ H=>H)(nonexpr_call_expr_ids m final Frame)Exprs).
Qed.
End AguaLFrontMixedSourceState.
Print Assumptions AguaLFrontMixedSourceState.mixed_source_state.
