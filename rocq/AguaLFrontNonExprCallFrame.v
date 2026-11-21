(** Pool hydration followed by name/level-only writes preserves every old
    expression resource, while allowing actual names and levels to grow. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaLiteralPoolBounded
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListColumnStore AguaLArenaLiteralGraphStore
 AguaLArenaExprObservation AguaLArenaMemoLayout AguaLFrontStringWriteFrame AguaLFrontStringExprObserved AguaLFrontStringLevelFrame
 AguaLFrontConstantSevenStores AguaLFrontTripleExprStores AguaLFrontConstantPrefixFrame AguaLFrontConstantCallFrame AguaLFrontTableFrame
 AguaLFrontUniverseListStoreFrame AguaLFrontLiteralStoreFrame AguaLFrontNonExprFrame AguaLFrontNonExprResources AguaLFrontNonExprStores AguaLFrontNonExprObserved.
Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaLiteralPoolBounded
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListColumnStore AguaLArenaLiteralGraphStore
 AguaLArenaExprObservation AguaLArenaMemoLayout AguaLFrontStringWriteFrame AguaLFrontStringExprObserved AguaLFrontStringLevelFrame
 AguaLFrontConstantSevenStores AguaLFrontTripleExprStores AguaLFrontConstantPrefixFrame AguaLFrontConstantCallFrame AguaLFrontTableFrame
 AguaLFrontUniverseListStoreFrame AguaLFrontLiteralStoreFrame AguaLFrontNonExprFrame AguaLFrontNonExprResources AguaLFrontNonExprStores AguaLFrontNonExprObserved.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNonExprCallFrame.
Definition NonExprCallFrame m final:=exists written,StringWriteFrame m written /\PoolPrefixAgree m written(poolTop m) /\
 U(poolTop m)<=U(poolTop written) /\PoolOK written /\NonExprFrame written final.
Theorem nonexpr_plain_call m final:PoolOK m->NonExprFrame m final->NonExprCallFrame m final.
Proof. intros Pool Frame;exists m;split;[constructor;intros;reflexivity|split;[apply pool_prefix_reflexive|split;[reflexivity|auto]]]. Qed.
Theorem nonexpr_call_pool m final:NonExprCallFrame m final->PoolOK final.
Proof. intros[w[A[B[C[D E]]]]];exact(nonexpr_pool w final E D). Qed.
Theorem nonexpr_call_literals m final:NonExprCallFrame m final->LiteralPoolBounded m->LiteralPoolBounded final.
Proof.
 intros[w[Write[Prefix[Top[Pool Frame]]]]]Bounds;apply(nonexpr_literals w final Frame).
 exact(literal_pool_bounded_string m w Write Top Bounds).
Qed.
Theorem nonexpr_call_list_bounds m final:NonExprCallFrame m final->UniverseListPoolBounded m->UniverseListPoolBounded final.
Proof.
 intros[w[Write[Prefix[Top[Pool Frame]]]]]Bounds;apply(nonexpr_list_bounds w final Frame).
 exact(universe_list_pool_bounded_frame m w Write Top Bounds).
Qed.
Theorem nonexpr_call_lists lists m final:NonExprCallFrame m final->UniverseListPoolBounded m->
 UniverseListColumns m(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 UniverseListColumns final(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists).
Proof.
 intros[w[Write[Prefix[Top[Pool Frame]]]]]Bounds Store;apply(nonexpr_list_columns w final _ _ _ Frame).
 exact(universe_list_columns_pool_frame m w _ _ _ Write Prefix Bounds Store).
Qed.
Theorem nonexpr_call_observed graph m final:NonExprCallFrame m final->LiteralPoolBounded m->ExprObserved graph m->ExprObserved graph final.
Proof.
 intros[w[Write[Prefix[Top[Pool Frame]]]]]Bounds Observed;apply(nonexpr_observed graph w final Frame).
 exact(string_expr_observed graph m w Write Prefix Bounds Observed).
Qed.
Theorem nonexpr_call_triples graph m final:NonExprCallFrame m final->TripleExprStores graph m->TripleExprStores graph final.
Proof.
 intros[w[Write[Prefix[Top[Pool Frame]]]]]Store;apply(nonexpr_triple_stores graph w final Frame).
 exact(triple_stores_string graph m w Write Store).
Qed.
Theorem nonexpr_call_constants graph m final:NonExprCallFrame m final->ConstExprStore graph m->ConstExprStore graph final.
Proof.
 intros[w[Write[Prefix[Top[Pool Frame]]]]]Store;apply(nonexpr_constants graph w final Frame).
 eapply string_packed_column;try discriminate;[exact Write|exact Store].
Qed.
Theorem nonexpr_call_literal_graph graph m final persistent scratch:NonExprCallFrame m final->LiteralPoolBounded m->
 LiteralGraphStore graph m persistent scratch->LiteralGraphStore graph final persistent scratch.
Proof.
 intros[w[Write[Prefix[Top[Pool Frame]]]]]Bounds Store;apply(nonexpr_literal_graph graph w final persistent scratch Frame).
 exact(literal_graph_pool_frame graph m w persistent scratch Write Prefix Bounds Store).
Qed.
Theorem nonexpr_call_expr_ids m final:NonExprCallFrame m final->FrontTableFrame 66(W 72)(MemoSchema 74(W 68))m final.
Proof.
 intros[w[Write[Prefix[Top[Pool Frame]]]]];eapply front_table_frame_trans.
 - exact(string_expr_table_frame m w Write).
 - exact(nonexpr_ids w final Frame).
Qed.
End AguaLFrontNonExprCallFrame.
Print Assumptions AguaLFrontNonExprCallFrame.nonexpr_call_literal_graph.
Print Assumptions AguaLFrontNonExprCallFrame.nonexpr_call_expr_ids.
