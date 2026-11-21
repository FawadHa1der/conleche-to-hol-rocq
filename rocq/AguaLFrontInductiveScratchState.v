(** The actual inductive parser scratch footprint preserves the complete
    mixed frontend state, including every byte-backed literal. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words Frontend AguaLArenaNameLevelState AguaLArenaSchemas AguaLArenaPool
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontNameTableFrame AguaLFrontLevelTableFrame
 AguaLFrontNamePoolReadFrame AguaLFrontNonExprCallFrame AguaLFrontMixedSourceState AguaLFrontInductiveScratchFrame.
Import X64Words AguaLArenaNameLevelState AguaLArenaSchemas AguaLArenaPool
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontNameTableFrame AguaLFrontLevelTableFrame
 AguaLFrontNamePoolReadFrame AguaLFrontNonExprCallFrame AguaLFrontMixedSourceState AguaLFrontInductiveScratchFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveScratchState.
Theorem inductive_scratch_source_state names levels lists graph persistent scratch m final handles nameHandles levelHandles st st':
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st->
 InductiveScratchFrame m final->st_names st'=st_names st->st_levels st'=st_levels st->st_exprs st'=st_exprs st->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles st'.
Proof.
 intros State Frame NamesSame LevelsSame ExprsSame.
 pose proof State as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 pose proof(inductive_scratch_shared_state names levels m final Frame Shared)as Shared'.
 eapply mixed_source_state.
 - exact State.
 - apply nonexpr_plain_call;[exact Pool|apply inductive_scratch_nonexpr_frame;exact Frame].
 - intros h value Read;exact Read.
 - intros h value datum Read;exact Read.
 - exact Shared'.
 - eapply name_pool_read_frame;[apply inductive_scratch_store_frame;exact Frame|unfold poolTop;apply inductive_scratch_frame_control;exact Frame|exact NameBounds].
 - rewrite NamesSame;eapply front_name_table_frame.
   + exact(state_names _ _ _ Shared).
   + exact(state_names _ _ _ Shared').
   + intros h value Read;exact Read.
   + apply inductive_scratch_table_frame;try exact Frame;unfold InductiveScratchArray;simpl;intuition discriminate.
   + exact Names.
 - rewrite LevelsSame;eapply front_level_table_names_frame.
   + exact(state_names _ _ _ Shared).
   + exact(state_names _ _ _ Shared').
   + intros h value Read;exact Read.
   + exact(state_levels _ _ _ Shared').
   + apply inductive_scratch_table_frame;try exact Frame;unfold InductiveScratchArray;simpl;intuition discriminate.
   + exact Levels.
 - exact ExprsSame.
Qed.
End AguaLFrontInductiveScratchState.
Print Assumptions AguaLFrontInductiveScratchState.inductive_scratch_source_state.
