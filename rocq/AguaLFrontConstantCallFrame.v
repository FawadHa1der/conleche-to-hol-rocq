(** Pool hydration, list interning and constant interning retain all source
    ID tables. Their separate footprints are derived from actual execution. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaExtraConstructorFrame AguaLArenaNameLevelState AguaLFrontTableFrame AguaLFrontStringWriteFrame AguaLFrontStringIdFrame
 AguaLFrontUniverseListMemoryFrame AguaLFrontUniverseListStateFrame AguaLFrontConstantMemoryFrame AguaLFrontConstantStateFrame
 AguaLFrontConstantPrefixFrame AguaLFrontNameTable AguaLFrontNameTableFrame.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaExtraConstructorFrame AguaLArenaNameLevelState AguaLFrontTableFrame AguaLFrontStringWriteFrame AguaLFrontStringIdFrame
 AguaLFrontUniverseListMemoryFrame AguaLFrontUniverseListStateFrame AguaLFrontConstantMemoryFrame AguaLFrontConstantStateFrame
 AguaLFrontConstantPrefixFrame AguaLFrontNameTable AguaLFrontNameTableFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontConstantCallFrame.
Definition ConstantCallFrame m final:=exists built,ConstantPrefixFrame m built /\ExtraConstructorFrame CConst 60 built final.
Theorem string_expr_table_frame m final:StringWriteFrame m final->FrontTableFrame 66(W 72)(MemoSchema 74(W 68))m final.
Proof.
 intro Frame;constructor.
 - apply(string_frame_arrays _ _ Frame);discriminate.
 - apply(string_frame_control _ _ Frame);discriminate.
 - split;[apply(string_frame_arrays _ _ Frame);discriminate|split;[apply(string_frame_control _ _ Frame);discriminate|apply(string_frame_sizes _ _ Frame)]].
Qed.
Theorem constant_call_expr_frame m final:ConstantCallFrame m final->FrontTableFrame 66(W 72)(MemoSchema 74(W 68))m final.
Proof.
 intros[built[[written[Pool[Prefix[Top Lists]]]]Const]];eapply front_table_frame_trans.
 - exact(string_expr_table_frame m written Pool).
 - eapply front_table_frame_trans;[exact(universe_list_extra_expr_table written built Lists)|exact(constant_extra_expr_table built final Const)].
Qed.
Theorem constant_call_name_frame m final:ConstantCallFrame m final->FrontTableFrame 64(W 70)(MemoSchema 72(W 64))m final.
Proof.
 intros[built[[written[Pool[Prefix[Top Lists]]]]Const]];eapply front_table_frame_trans.
 - exact(proj1(string_front_tables_frame m written Pool)).
 - eapply front_table_frame_trans;[exact(universe_list_extra_name_table written built Lists)|exact(constant_extra_name_table built final Const)].
Qed.
Theorem constant_call_name_table names levels m final handles values:
 ConstantCallFrame m final->NameLevelState names levels m->NameLevelState names levels final->
 FrontNameTable m handles values->FrontNameTable final handles values.
Proof.
 intros Frame Before After Table;exact(front_name_table_frame names names m final handles values(state_names _ _ _ Before)
 (state_names _ _ _ After)(fun _ _ H=>H)(constant_call_name_frame m final Frame)Table).
Qed.
End AguaLFrontConstantCallFrame.
Print Assumptions AguaLFrontConstantCallFrame.constant_call_expr_frame.
Print Assumptions AguaLFrontConstantCallFrame.constant_call_name_table.
