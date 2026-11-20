(** Seven expression constructors preserve source name and level tables. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaExprPackedUpdate AguaLArenaExtraConstructorFrame AguaLArenaNameLevelState
 AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLFrontNameTable AguaLFrontNameTableFrame AguaLFrontLevelTable
 AguaLFrontBasicLineFrame AguaLFrontTripleLineFrame.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaExprPackedUpdate AguaLArenaExtraConstructorFrame AguaLArenaNameLevelState
 AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLFrontNameTable AguaLFrontNameTableFrame AguaLFrontLevelTable
 AguaLFrontBasicLineFrame AguaLFrontTripleLineFrame.
Unset Implicit Arguments.
Module AguaLFrontSevenLineFrame.
Definition SevenLineFrame m mf:=BasicLineFrame m mf \/exists kind,TripleLineFrame kind m mf.
Theorem seven_basic_name_frame m mf:BasicLineFrame m mf->FrontTableFrame 64(W 70)(MemoSchema 72(W 64))m mf.
Proof.
 intros[built[Constructor Id]];eapply front_table_frame_trans;[|apply triple_expr_id_name_frame;exact Id].
 destruct Constructor as[Frame|[Frame|[k Frame]]].
 - apply constructor_name_table_frame with(c:=CBVar);exact Frame.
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
Theorem seven_line_shared names levels m mf:SevenLineFrame m mf->NameLevelState names levels m->NameLevelState names levels mf.
Proof. intros[Frame|[kind Frame]]Shared;[eapply basic_line_shared|eapply triple_line_shared];eassumption. Qed.
Theorem seven_line_name_table names levels m mf handles values:SevenLineFrame m mf->
 NameLevelState names levels m->FrontNameTable m handles values->FrontNameTable mf handles values.
Proof.
 intros[Frame|[kind Frame]]Shared Table;[|eapply triple_line_name_table;eassumption].
 pose proof(basic_line_shared names levels m mf Frame Shared)as Final.
 eapply front_name_table_frame with(names:=names)(names':=names)(before:=m).
 - exact(state_names _ _ _ Shared).
 - exact(state_names _ _ _ Final).
 - intros h node Read;exact Read.
 - apply seven_basic_name_frame;exact Frame.
 - exact Table.
Qed.
Theorem seven_line_level_table names levels m mf handles values:SevenLineFrame m mf->
 NameLevelState names levels m->FrontLevelTable levels m handles values->FrontLevelTable levels mf handles values.
Proof. intros[Frame|[kind Frame]]Shared Table;[eapply basic_line_level_table|eapply triple_line_level_table];eassumption. Qed.
End AguaLFrontSevenLineFrame.
Print Assumptions AguaLFrontSevenLineFrame.seven_line_name_table.
