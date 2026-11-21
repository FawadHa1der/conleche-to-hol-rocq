(** Full literal, triple and constant hash-cons stores survive the disjoint
    original name/level footprints, including all projected literal meanings. *)
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
 AguaLArenaExprGraph AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout AguaLArenaSortStoreFrames AguaLMetadataTripleReadFrame
 AguaLArenaUniverseListRelation AguaLArenaLiteralGraphStore AguaLFrontLiteralReadFrame
 AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontConstantPrefixFrame AguaLFrontNonExprFrame AguaLFrontNonExprResources.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
 AguaLArenaExprGraph AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout AguaLArenaSortStoreFrames AguaLMetadataTripleReadFrame
 AguaLArenaUniverseListRelation AguaLArenaLiteralGraphStore AguaLFrontLiteralReadFrame
 AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontConstantPrefixFrame AguaLFrontNonExprFrame AguaLFrontNonExprResources.
Unset Implicit Arguments.
Module AguaLFrontNonExprStores.
Theorem nonexpr_literal_graph graph m final persistent scratch:NonExprFrame m final->
 LiteralGraphStore graph m persistent scratch->LiteralGraphStore graph final persistent scratch.
Proof.
 intros Frame[Raw VP VS PP PS];constructor;try assumption.
 apply(literal_read_frame_store m final _ _ _ (nonexpr_store _ _ Frame CLit(or_introl eq_refl)));[|exact Raw].
 intros o l;apply pool_words_arrays_frame;apply(nonexpr_arrays _ _ Frame);left;reflexivity.
Qed.
Theorem nonexpr_triple_stores graph m final:NonExprFrame m final->TripleExprStores graph m->TripleExprStores graph final.
Proof.
 intros Frame[[Bvar Sort Packed]Triples];constructor;[constructor|].
 - unfold BvarExprStore in *;apply read_framed_word_store with(m:=m);[apply(nonexpr_store _ _ Frame);left;reflexivity|exact Bvar].
 - unfold SortStore in *;apply read_framed_word_column with(m:=m).
   + apply(nonexpr_store _ _ Frame);left;reflexivity.
   + intro t;apply(nonexpr_arrays _ _ Frame);right;right;left;reflexivity.
   + exact Sort.
 - intro k;unfold PackedExprStore in *;apply read_framed_packed_store with(m:=m).
   + apply(nonexpr_store _ _ Frame);left;destruct k;reflexivity.
   + exact(Packed k).
 - intro k;unfold TripleExprStore in *;apply read_framed_triple_store with(m:=m).
   + apply(nonexpr_store _ _ Frame);left;destruct k;reflexivity.
   + exact(Triples k).
Qed.
End AguaLFrontNonExprStores.
Print Assumptions AguaLFrontNonExprStores.nonexpr_literal_graph.
Print Assumptions AguaLFrontNonExprStores.nonexpr_triple_stores.
