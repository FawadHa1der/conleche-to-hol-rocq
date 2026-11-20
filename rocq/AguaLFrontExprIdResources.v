(** Expression ID insertion preserves the pool, name/level tables and
    the complete physical constant store needed by subsequent lines. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaNamePoolBounded
 AguaLArenaNameLevelState AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
 AguaLFrontExprIdFrame AguaLFrontExprIdListFrame AguaLFrontConstantPrefixFrame
 AguaLFrontNameTable AguaLFrontNameTableFrame AguaLFrontLevelTable AguaLFrontLevelTableFrame AguaLFrontTripleLineFrame AguaLFrontBasicLineFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaNamePoolBounded
 AguaLArenaNameLevelState AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
 AguaLFrontExprIdFrame AguaLFrontExprIdListFrame AguaLFrontConstantPrefixFrame
 AguaLFrontNameTable AguaLFrontNameTableFrame AguaLFrontLevelTable AguaLFrontLevelTableFrame AguaLFrontTripleLineFrame AguaLFrontBasicLineFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontExprIdResources.
Theorem expr_id_pool_ok m final:FrontExprIdFrame m final->PoolOK m->PoolOK final.
Proof.
 intros Frame Pool;assert(Saved:poolSavedTop final=poolSavedTop m).
 { unfold poolSavedTop,readWord;rewrite(expr_id_nonfront_array m final(tier0 62)Frame)by discriminate;reflexivity. }
 unfold PoolOK,poolCapacity;rewrite !(front_expr_id_sizes _ _ Frame),(expr_id_pool_top m final Frame),Saved;exact Pool.
Qed.
Theorem expr_id_name_bounded m final:FrontExprIdFrame m final->NamePoolBounded m->NamePoolBounded final.
Proof.
 intros Frame Bounds;pose proof(front_expr_id_store_frame CStr m final Frame)as Read.
 intros t i Tier Index;rewrite(read_frame_count _ _ _ Read t Tier)in Index.
 rewrite !(read_framed_field _ m final t i _ Read),(expr_id_pool_top m final Frame);exact(Bounds t i Tier Index).
Qed.
Theorem expr_id_const_store graph m final:FrontExprIdFrame m final->ConstExprStore graph m->ConstExprStore graph final.
Proof.
 intros Frame Store;eapply read_framed_packed_column;[exact(front_expr_id_store_frame CConst m final Frame)| |exact Store].
 intro t;apply expr_id_nonfront_array;try exact Frame;try discriminate;intro E;apply(f_equal arr)in E;discriminate.
Qed.
Theorem expr_id_name_table names levels m final handles values:
 FrontExprIdFrame m final->NameLevelState names levels m->FrontNameTable m handles values->FrontNameTable final handles values.
Proof.
 intros Frame State Table;pose proof(front_expr_id_shared_state names levels _ _ Frame State)as FinalState.
 exact(front_name_table_frame names names m final handles values(state_names _ _ _ State)(state_names _ _ _ FinalState)
 (fun _ _ H=>H)(triple_expr_id_name_frame _ _ Frame)Table).
Qed.
Theorem expr_id_level_table names levels m final handles values:
 FrontExprIdFrame m final->NameLevelState names levels m->FrontLevelTable levels m handles values->FrontLevelTable levels final handles values.
Proof.
 intros Frame State Table;pose proof(front_expr_id_shared_state names levels _ _ Frame State)as FinalState.
 exact(front_level_table_names_frame names names levels m final handles values(state_names _ _ _ State)(state_names _ _ _ FinalState)
 (fun _ _ H=>H)(state_levels _ _ _ FinalState)(expr_id_level_frame _ _ Frame)Table).
Qed.
End AguaLFrontExprIdResources.
Print Assumptions AguaLFrontExprIdResources.expr_id_pool_ok.
Print Assumptions AguaLFrontExprIdResources.expr_id_const_store.
