(** All retained expression, literal and universe-list stores survive reset. *)
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaExprReadFrame AguaLArenaExprObservation
 AguaLArenaSortStoreFrames AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLMetadataTripleReadFrame
 AguaLFrontConstantPrefixFrame AguaLArenaLiteralGraphStore AguaLFrontLiteralReadFrame
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation
 AguaLArenaUniverseListPhysical AguaLArenaColumns AguaLFrontResetCode AguaLFrontResetFrame AguaLFrontResetStores AguaLFrontResetPool.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaExprReadFrame AguaLArenaExprObservation
 AguaLArenaSortStoreFrames AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLMetadataTripleReadFrame
 AguaLFrontConstantPrefixFrame AguaLArenaLiteralGraphStore AguaLFrontLiteralReadFrame
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation
 AguaLArenaUniverseListPhysical AguaLArenaColumns AguaLFrontResetCode AguaLFrontResetFrame AguaLFrontResetStores AguaLFrontResetPool.
Unset Implicit Arguments.
Module AguaLFrontResetGraphs.
Local Opaque frontResetMemory.
Lemma reset_expr_observed graph m:ExprObserved graph m->ExprObserved graph(frontResetMemory m).
Proof. intro Observed;eapply expr_observed_read_frame;[intro c;apply reset_store_read|apply reset_pool_read|exact Observed]. Qed.
Lemma reset_basic_stores graph m:BasicExprStores graph m->BasicExprStores graph(frontResetMemory m).
Proof.
 intros[Bvars Sorts Packed];constructor.
 - unfold BvarExprStore in *;eapply read_framed_word_store;[apply reset_store_read|exact Bvars].
 - unfold SortStore in *;eapply read_framed_word_column;[apply reset_store_read| |exact Sorts].
   intro t;apply reset_arrays;intro Same;apply(f_equal arr)in Same;discriminate.
 - intro kind;unfold PackedExprStore in *;eapply read_framed_packed_store;[apply reset_store_read|exact(Packed kind)].
Qed.
Lemma reset_triple_stores graph m:TripleExprStores graph m->TripleExprStores graph(frontResetMemory m).
Proof.
 intros[Basic Triples];constructor;[apply reset_basic_stores;exact Basic|].
 intro kind;unfold TripleExprStore in *;eapply read_framed_triple_store;[apply reset_store_read|exact(Triples kind)].
Qed.
Lemma reset_literal_graph graph m persistent scratch:
 LiteralGraphStore graph m persistent scratch->LiteralGraphStore graph(frontResetMemory m)persistent scratch.
Proof.
 intros[Store VP VS PP PS];constructor.
 - eapply literal_read_frame_store;[apply reset_store_read|apply reset_pool_words|exact Store].
 - exact VP.
 - exact VS.
 - exact PP.
 - exact PS.
Qed.
Lemma reset_universe_columns m on persistent scratch:
 UniverseListColumns m on persistent scratch->UniverseListColumns(frontResetMemory m)on persistent scratch.
Proof.
 intros[Store[P S]];split.
 - eapply read_framed_store;[apply reset_store_read| | | |exact Store].
   + intros t i key;unfold UniverseListConsRecord,universeListRecord.
     rewrite reset_pool_words,!(read_framed_field _ _ _ _ _ _ (reset_store_read CLevels m));auto.
   + intros t i;unfold universeListStoredHash;apply read_framed_field;apply reset_store_read.
   + intros t i key;unfold universeListStoredHash;rewrite(read_framed_field _ _ _ _ _ _ (reset_store_read CLevels m));auto.
 - split;unfold ColumnRelation,DerivedRelation in *;unfold readWord in *;
   rewrite reset_arrays by(intro Same;apply(f_equal arr)in Same;discriminate);assumption.
Qed.
Lemma reset_constant_store graph m:ConstExprStore graph m->ConstExprStore graph(frontResetMemory m).
Proof.
 intro Store;unfold ConstExprStore in *;eapply read_framed_packed_column;[apply reset_store_read| |exact Store].
 intro t;apply reset_arrays;intro Same;apply(f_equal arr)in Same;discriminate.
Qed.
End AguaLFrontResetGraphs.
Print Assumptions AguaLFrontResetGraphs.reset_universe_columns.
Print Assumptions AguaLFrontResetGraphs.reset_literal_graph.
