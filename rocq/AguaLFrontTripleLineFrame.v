(** Source name/level tables survive the real triple constructor and ID put. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaTripleExprLayout AguaLMetadataTripleReadFrame AguaLArenaExtraConstructorFrame AguaLFrontTripleExtraFrame
 AguaLArenaNameLevelState AguaLFrontExprIdFrame AguaLFrontTableFrame AguaLFrontBasicLineFrame
 AguaLFrontNameTable AguaLFrontNameTableFrame AguaLFrontLevelTable AguaLFrontLevelTableFrame.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaTripleExprLayout AguaLMetadataTripleReadFrame AguaLArenaExtraConstructorFrame AguaLFrontTripleExtraFrame
 AguaLArenaNameLevelState AguaLFrontExprIdFrame AguaLFrontTableFrame AguaLFrontBasicLineFrame
 AguaLFrontNameTable AguaLFrontNameTableFrame AguaLFrontLevelTable AguaLFrontLevelTableFrame.
Unset Implicit Arguments.
Module AguaLFrontTripleLineFrame.
Definition TripleLineFrame kind m mf:=exists built,ExtraConstructorFrame(tripleExprConstructor kind)(tripleMetadataColumn kind)m built /\FrontExprIdFrame built mf.
Theorem triple_line_shared kind names levels m mf:TripleLineFrame kind m mf->NameLevelState names levels m->NameLevelState names levels mf.
Proof. intros[built[Constructor Id]]Shared;apply front_expr_id_shared_state with(m:=built);[exact Id|eapply triple_extra_name_level_state;[exact Constructor|exact Shared]]. Qed.
Theorem triple_extra_name_table kind m mf:ExtraConstructorFrame(tripleExprConstructor kind)(tripleMetadataColumn kind)m mf->FrontTableFrame 64(W 70)(MemoSchema 72(W 64))m mf.
Proof.
 intro Frame;constructor.
 - apply(extra_arrays _ _ _ _ Frame);destruct kind;discriminate.
 - apply(extra_control _ _ _ _ Frame);destruct kind;discriminate.
 - split;[apply(extra_arrays _ _ _ _ Frame);destruct kind;discriminate|];split;
 [apply(extra_control _ _ _ _ Frame);destruct kind;discriminate|exact(extra_control_size _ _ _ _ Frame)].
Qed.
Theorem triple_extra_level_table kind m mf:ExtraConstructorFrame(tripleExprConstructor kind)(tripleMetadataColumn kind)m mf->FrontTableFrame 65(W 71)(MemoSchema 73(W 66))m mf.
Proof.
 intro Frame;constructor.
 - apply(extra_arrays _ _ _ _ Frame);destruct kind;discriminate.
 - apply(extra_control _ _ _ _ Frame);destruct kind;discriminate.
 - split;[apply(extra_arrays _ _ _ _ Frame);destruct kind;discriminate|];split;
 [apply(extra_control _ _ _ _ Frame);destruct kind;discriminate|exact(extra_control_size _ _ _ _ Frame)].
Qed.
Theorem triple_expr_id_name_frame m mf:FrontExprIdFrame m mf->FrontTableFrame 64(W 70)(MemoSchema 72(W 64))m mf.
Proof.
 intro Frame;constructor.
 - apply(front_expr_id_arrays _ _ Frame);[unfold FrontExprIdArray;cbn[arr tier0 In];intuition discriminate|discriminate].
 - apply(front_expr_id_control _ _ Frame);unfold FrontExprIdCounter;cbn[In];intuition discriminate.
 - split.
   + apply(front_expr_id_arrays _ _ Frame);[unfold FrontExprIdArray;cbn[arr tier0 In];intuition discriminate|discriminate].
   + split;[apply(front_expr_id_control _ _ Frame);unfold FrontExprIdCounter;cbn[In];intuition discriminate|apply(front_expr_id_sizes _ _ Frame)].
Qed.
Theorem triple_line_name_table kind names levels m mf handles values:TripleLineFrame kind m mf->
 NameLevelState names levels m->FrontNameTable m handles values->FrontNameTable mf handles values.
Proof.
 intros Frame Shared Table;pose proof(triple_line_shared kind names levels m mf Frame Shared)as Final.
 eapply front_name_table_frame with(names:=names)(names':=names)(before:=m).
 - exact(state_names _ _ _ Shared).
 - exact(state_names _ _ _ Final).
 - intros h node Read;exact Read.
 - destruct Frame as[built[Constructor Id]];eapply front_table_frame_trans;
 [apply triple_extra_name_table with(kind:=kind);exact Constructor|apply triple_expr_id_name_frame;exact Id].
 - exact Table.
Qed.
Theorem triple_line_level_table kind names levels m mf handles values:TripleLineFrame kind m mf->
 NameLevelState names levels m->FrontLevelTable levels m handles values->FrontLevelTable levels mf handles values.
Proof.
 intros Frame Shared Table;pose proof(triple_line_shared kind names levels m mf Frame Shared)as Final.
 eapply front_level_table_names_frame with(names:=names)(names':=names)(before:=m).
 - exact(state_names _ _ _ Shared).
 - exact(state_names _ _ _ Final).
 - intros h node Read;exact Read.
 - exact(state_levels _ _ _ Final).
 - destruct Frame as[built[Constructor Id]];eapply front_table_frame_trans;
 [apply triple_extra_level_table with(kind:=kind);exact Constructor|apply expr_id_level_frame;exact Id].
 - exact Table.
Qed.
End AguaLFrontTripleLineFrame.
Print Assumptions AguaLFrontTripleLineFrame.triple_line_name_table.
Print Assumptions AguaLFrontTripleLineFrame.triple_line_level_table.
