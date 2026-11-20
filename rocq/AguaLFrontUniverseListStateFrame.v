(** Actual list interning preserves decoded source tables and pool allocation
    invariants; only CLevels records, slots, counts and metadata can change. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaStoreReadFrame AguaLArenaExtraReadFrame
 AguaLArenaExtraConstructorFrame AguaLArenaExtraProtectedMemory AguaLArenaNameLevelState
 AguaLFrontTableFrame AguaLFrontNameTable AguaLFrontNameTableFrame AguaLFrontLevelTable AguaLFrontLevelTableFrame
 AguaLFrontUniverseListMemoryFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaStoreReadFrame AguaLArenaExtraReadFrame
 AguaLArenaExtraConstructorFrame AguaLArenaExtraProtectedMemory AguaLArenaNameLevelState
 AguaLFrontTableFrame AguaLFrontNameTable AguaLFrontNameTableFrame AguaLFrontLevelTable AguaLFrontLevelTableFrame
 AguaLFrontUniverseListMemoryFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniverseListStateFrame.
Local Opaque U W add.
Theorem universe_list_extra_name_table m mf:ExtraConstructorFrame CLevels 58 m mf->
 FrontTableFrame 64(W 70)(MemoSchema 72(W 64))m mf.
Proof.
 intro Frame;constructor.
 - apply(extra_arrays _ _ _ _ Frame);discriminate.
 - apply(extra_control _ _ _ _ Frame);discriminate.
 - split;[apply(extra_arrays _ _ _ _ Frame);discriminate|];split;
 [apply(extra_control _ _ _ _ Frame);discriminate|exact(extra_control_size _ _ _ _ Frame)].
Qed.
Theorem universe_list_extra_level_table m mf:ExtraConstructorFrame CLevels 58 m mf->
 FrontTableFrame 65(W 71)(MemoSchema 73(W 66))m mf.
Proof.
 intro Frame;constructor.
 - apply(extra_arrays _ _ _ _ Frame);discriminate.
 - apply(extra_control _ _ _ _ Frame);discriminate.
 - split;[apply(extra_arrays _ _ _ _ Frame);discriminate|];split;
 [apply(extra_control _ _ _ _ Frame);discriminate|exact(extra_control_size _ _ _ _ Frame)].
Qed.
Theorem universe_list_name_table_frame names levels m mf handles values:
 ExtraConstructorFrame CLevels 58 m mf->NameLevelState names levels m->
 FrontNameTable m handles values->FrontNameTable mf handles values.
Proof.
 intros Frame State Table;pose proof(universe_list_extra_name_level_state names levels m mf Frame State)as Final.
 exact(front_name_table_frame names names m mf handles values(state_names _ _ _ State)(state_names _ _ _ Final)
  (fun _ _ H=>H)(universe_list_extra_name_table m mf Frame)Table).
Qed.
Theorem universe_list_level_table_frame names levels m mf handles values:
 ExtraConstructorFrame CLevels 58 m mf->NameLevelState names levels m->
 FrontLevelTable levels m handles values->FrontLevelTable levels mf handles values.
Proof.
 intros Frame State Table;pose proof(universe_list_extra_name_level_state names levels m mf Frame State)as Final.
 exact(front_level_table_names_frame names names levels m mf handles values(state_names _ _ _ State)(state_names _ _ _ Final)
  (fun _ _ H=>H)(state_levels _ _ _ Final)(universe_list_extra_level_table m mf Frame)Table).
Qed.
Theorem universe_list_extra_top m mf:ExtraConstructorFrame CLevels 58 m mf->poolTop mf=poolTop m.
Proof. intro Frame;unfold poolTop;apply(extra_control _ _ _ _ Frame);discriminate. Qed.
Theorem universe_list_extra_name_bounded m mf:ExtraConstructorFrame CLevels 58 m mf->NamePoolBounded m->NamePoolBounded mf.
Proof.
 intros Frame Bound;pose proof(extra_store_read_frame CLevels CStr 58 m mf ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame)as Read.
 intros t i Tier Index;rewrite(read_frame_count _ _ _ Read t Tier)in Index.
 rewrite !(read_framed_field _ m mf t i _ Read),(universe_list_extra_top m mf Frame);exact(Bound t i Tier Index).
Qed.
Theorem universe_list_storage_pool m mf:ExtraStoreFrame 39 40 58(W 40)m mf->PoolOK m->PoolOK mf.
Proof.
 intros Frame Pool;assert(Top:poolTop mf=poolTop m).
 { unfold poolTop;apply(extra_frame_control _ _ _ _ _ _ Frame);discriminate. }
 assert(Saved:poolSavedTop mf=poolSavedTop m).
 { unfold poolSavedTop,readWord;rewrite(extra_frame_arrays _ _ _ _ _ _ Frame(tier0 62));try discriminate;reflexivity. }
 unfold PoolOK,poolCapacity;rewrite !(extra_frame_sizes _ _ _ _ _ _ Frame),Top,Saved;exact Pool.
Qed.
End AguaLFrontUniverseListStateFrame.
Print Assumptions AguaLFrontUniverseListStateFrame.universe_list_level_table_frame.
Print Assumptions AguaLFrontUniverseListStateFrame.universe_list_storage_pool.
