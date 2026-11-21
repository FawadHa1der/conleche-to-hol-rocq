(** Exact pool-write and literal-constructor footprints preserve every shared
    resource and all source-ID storage used by subsequent mixed expressions. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaProtectedObservations
 AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLArenaUniverseListGraph AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLArenaMemoLayout AguaLFrontStringWriteFrame AguaLFrontStringStateFrame AguaLFrontStringIdFrame AguaLFrontStringLevelFrame
 AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLFrontExprTable AguaLFrontConstantCallFrame AguaLFrontConstantSevenStores
 AguaLFrontTripleExprStores AguaLFrontConstantPrefixFrame AguaLFrontUniverseListStoreFrame AguaLFrontLiteralConstructorStores AguaLFrontLiteralListFrame.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaProtectedObservations
 AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLArenaUniverseListGraph AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLArenaMemoLayout AguaLFrontStringWriteFrame AguaLFrontStringStateFrame AguaLFrontStringIdFrame AguaLFrontStringLevelFrame
 AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLFrontExprTable AguaLFrontConstantCallFrame AguaLFrontConstantSevenStores
 AguaLFrontTripleExprStores AguaLFrontConstantPrefixFrame AguaLFrontUniverseListStoreFrame AguaLFrontLiteralConstructorStores AguaLFrontLiteralListFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLiteralCallFrame.
Definition LiteralCallFrame m final:=exists written,StringWriteFrame m written /\PoolPrefixAgree m written(poolTop m) /\
 U(poolTop m)<=U(poolTop written) /\ConstructorFrame CLit written final.
Theorem literal_call_shared names levels m final:LiteralCallFrame m final->NamePoolBounded m->NameLevelState names levels m->
 NameLevelState names levels final.
Proof.
 intros[written[Write[Prefix[Top Frame]]]]Bounds State.
 apply(literal_name_level_state names levels written final Frame).
 exact(string_shared_state_frame names levels m written Write Prefix Bounds State).
Qed.
Theorem literal_call_name_bound m final:LiteralCallFrame m final->NamePoolBounded m->NamePoolBounded final.
Proof.
 intros[written[Write[Prefix[Top Frame]]]]Bounds.
 apply(other_constructor_pool_bounded CLit written final);[discriminate|exact Frame|].
 exact(string_write_pool_bounded m written Write Top Bounds).
Qed.
Theorem literal_call_list_bound m final:LiteralCallFrame m final->UniverseListPoolBounded m->UniverseListPoolBounded final.
Proof.
 intros[written[Write[Prefix[Top Frame]]]]Bounds.
 apply(literal_list_bounded written final Frame).
 exact(universe_list_pool_bounded_frame m written Write Top Bounds).
Qed.
Theorem literal_call_list_columns lists m final:LiteralCallFrame m final->UniverseListPoolBounded m->
 UniverseListColumns m(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 UniverseListColumns final(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists).
Proof.
 intros[written[Write[Prefix[Top Frame]]]]Bounds Store.
 apply(literal_list_columns written final _ _ _ Frame).
 exact(universe_list_columns_pool_frame m written _ _ _ Write Prefix Bounds Store).
Qed.
Theorem literal_call_triple_stores graph m final:LiteralCallFrame m final->TripleExprStores graph m->TripleExprStores graph final.
Proof.
 intros[written[Write[Prefix[Top Frame]]]]Store.
 apply(literal_triple_stores graph written final Frame);exact(triple_stores_string graph m written Write Store).
Qed.
Theorem literal_call_constant_store graph m final:LiteralCallFrame m final->ConstExprStore graph m->ConstExprStore graph final.
Proof.
 intros[written[Write[Prefix[Top Frame]]]]Store.
 apply(literal_constant_store graph written final Frame).
 eapply string_packed_column;try discriminate;[exact Write|exact Store].
Qed.
Theorem literal_call_expr_table m final:LiteralCallFrame m final->FrontTableFrame 66(W 72)(MemoSchema 74(W 68))m final.
Proof.
 intros[written[Write[Prefix[Top Frame]]]];apply front_table_frame_trans with(b:=written).
 - exact(string_expr_table_frame m written Write).
 - exact(constructor_expr_table_frame CLit written final Frame).
Qed.
Theorem literal_call_name_table m final:LiteralCallFrame m final->FrontTableFrame 64(W 70)(MemoSchema 72(W 64))m final.
Proof.
 intros[written[Write[Prefix[Top Frame]]]];apply front_table_frame_trans with(b:=written).
 - exact(proj1(string_front_tables_frame m written Write)).
 - exact(constructor_name_table_frame CLit written final Frame).
Qed.
Theorem literal_call_level_table m final:LiteralCallFrame m final->FrontTableFrame 65(W 71)(MemoSchema 73(W 66))m final.
Proof.
 intros[written[Write[Prefix[Top Frame]]]];apply front_table_frame_trans with(b:=written).
 - exact(proj2(string_front_tables_frame m written Write)).
 - exact(constructor_level_table_frame CLit written final Frame).
Qed.
End AguaLFrontLiteralCallFrame.
Print Assumptions AguaLFrontLiteralCallFrame.literal_call_shared.
Print Assumptions AguaLFrontLiteralCallFrame.literal_call_list_columns.
Print Assumptions AguaLFrontLiteralCallFrame.literal_call_triple_stores.
Print Assumptions AguaLFrontLiteralCallFrame.literal_call_expr_table.
