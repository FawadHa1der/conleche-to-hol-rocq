(** The actual basic expression constructors and their source-ID writes
    preserve name/level arenas and the level source table. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaProtectedObservations AguaLArenaExtraConstructorFrame AguaLArenaExprPackedUpdate AguaLMkPackedLayout
 AguaLArenaNameLevelState AguaLArenaNameStoresProtected AguaLArenaLevelStoresProtected
 AguaLFrontSortMemoryFrame AguaLFrontPackedExtraFrame AguaLFrontExprIdFrame
 AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLFrontLevelTable AguaLFrontLevelTableFrame.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaProtectedObservations AguaLArenaExtraConstructorFrame AguaLArenaExprPackedUpdate AguaLMkPackedLayout
 AguaLArenaNameLevelState AguaLArenaNameStoresProtected AguaLArenaLevelStoresProtected
 AguaLFrontSortMemoryFrame AguaLFrontPackedExtraFrame AguaLFrontExprIdFrame
 AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLFrontLevelTable AguaLFrontLevelTableFrame.
Unset Implicit Arguments.
Module AguaLFrontBasicLineFrame.
Definition BasicConstructorFrame m mf:=ConstructorFrame CBVar m mf \/ExtraConstructorFrame CSort 59 m mf \/
 exists k,ExtraConstructorFrame(packedExprConstructor k)(packedMetadataColumn k)m mf.
Definition BasicLineFrame m mf:=exists built,BasicConstructorFrame m built /\FrontExprIdFrame built mf.
Theorem basic_constructor_shared names levels m mf:BasicConstructorFrame m mf->
 NameLevelState names levels m->NameLevelState names levels mf.
Proof.
 intros[Frame|[Frame|[k Frame]]]Shared.
 - destruct Shared as[Names Levels Built];constructor.
   + eapply name_stores_protected with(c:=CBVar)(m:=m);try discriminate;assumption.
   + eapply level_stores_protected with(c:=CBVar)(m:=m);try discriminate;assumption.
   + exact Built.
 - exact(sort_extra_name_level_state names levels _ _ Frame Shared).
 - exact(packed_extra_name_level_state k names levels _ _ Frame Shared).
Qed.
Theorem basic_constructor_level_frame m mf:BasicConstructorFrame m mf->
 FrontTableFrame 65(W 71)(MemoSchema 73(W 66))m mf.
Proof.
 intros[Frame|[Frame|[k Frame]]].
 - apply constructor_level_table_frame with(c:=CBVar);exact Frame.
 - constructor.
   + apply(extra_arrays _ _ _ _ Frame);discriminate.
   + apply(extra_control _ _ _ _ Frame);discriminate.
   + split;[apply(extra_arrays _ _ _ _ Frame);discriminate|];split;
     [apply(extra_control _ _ _ _ Frame);discriminate|exact(extra_control_size _ _ _ _ Frame)].
 - constructor.
   + apply(extra_arrays _ _ _ _ Frame);destruct k;discriminate.
   + apply(extra_control _ _ _ _ Frame);destruct k;discriminate.
   + split;[apply(extra_arrays _ _ _ _ Frame);destruct k;discriminate|];split;
     [apply(extra_control _ _ _ _ Frame);destruct k;discriminate|exact(extra_control_size _ _ _ _ Frame)].
Qed.
Theorem expr_id_level_frame m mf:FrontExprIdFrame m mf->FrontTableFrame 65(W 71)(MemoSchema 73(W 66))m mf.
Proof.
 intro Frame;constructor.
 - apply(front_expr_id_arrays _ _ Frame);[unfold FrontExprIdArray;cbn[arr tier0 In];intuition discriminate|discriminate].
 - apply(front_expr_id_control _ _ Frame);unfold FrontExprIdCounter;cbn[In];intuition discriminate.
 - split.
   + apply(front_expr_id_arrays _ _ Frame);[unfold FrontExprIdArray;cbn[arr tier0 In];intuition discriminate|discriminate].
   + split;[apply(front_expr_id_control _ _ Frame);unfold FrontExprIdCounter;cbn[In];intuition discriminate|apply(front_expr_id_sizes _ _ Frame)].
Qed.
Theorem basic_line_shared names levels m mf:BasicLineFrame m mf->NameLevelState names levels m->NameLevelState names levels mf.
Proof.
 intros[built[Constructor Id]]Shared;apply front_expr_id_shared_state with(m:=built);[exact Id|].
 eapply basic_constructor_shared;[exact Constructor|exact Shared].
Qed.
Theorem basic_line_level_table names levels m mf handles values:BasicLineFrame m mf->
 NameLevelState names levels m->FrontLevelTable levels m handles values->FrontLevelTable levels mf handles values.
Proof.
 intros Frame Shared Table;pose proof(basic_line_shared names levels m mf Frame Shared)as Final.
 eapply front_level_table_names_frame with(names:=names)(names':=names)(before:=m).
 - exact(state_names _ _ _ Shared).
 - exact(state_names _ _ _ Final).
 - intros h node Read;exact Read.
 - exact(state_levels _ _ _ Final).
 - destruct Frame as[built[Constructor Id]];eapply front_table_frame_trans;
   [apply basic_constructor_level_frame;exact Constructor|apply expr_id_level_frame;exact Id].
 - exact Table.
Qed.
End AguaLFrontBasicLineFrame.
Print Assumptions AguaLFrontBasicLineFrame.basic_line_level_table.
