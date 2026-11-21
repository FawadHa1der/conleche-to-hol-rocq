(** The actual literal constructor footprint preserves every nonliteral
    expression store and the complete shared name/level arena. *)
From ConLeche Require Import AguaL AguaLArenaSchemas AguaLArenaSchema AguaLArenaNameLevelState AguaLArenaProtectedMemory AguaLArenaProtectedObservations
 AguaLArenaNameStoresProtected AguaLArenaLevelStoresProtected AguaLArenaConstructorReadFrame AguaLArenaReadFrameStores
 AguaLArenaExprGraph AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout AguaLArenaSortStoreFrames AguaLMetadataTripleReadFrame
 AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontConstantPrefixFrame.
Import AguaL AguaLArenaSchemas AguaLArenaSchema AguaLArenaNameLevelState AguaLArenaProtectedMemory AguaLArenaProtectedObservations
 AguaLArenaNameStoresProtected AguaLArenaLevelStoresProtected AguaLArenaConstructorReadFrame AguaLArenaReadFrameStores
 AguaLArenaExprGraph AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout AguaLArenaSortStoreFrames AguaLMetadataTripleReadFrame
 AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontConstantPrefixFrame.
Unset Implicit Arguments.
Module AguaLFrontLiteralConstructorStores.
Theorem literal_name_level_state names levels m final:ConstructorFrame CLit m final->NameLevelState names levels m->NameLevelState names levels final.
Proof.
 intros Frame[Names Levels Built];constructor.
 - eapply name_stores_protected with(c:=CLit)(m:=m);try exact Frame;try exact Names;discriminate.
 - eapply level_stores_protected with(c:=CLit)(m:=m);try exact Frame;try exact Levels;discriminate.
 - exact Built.
Qed.
Theorem literal_triple_stores graph m final:ConstructorFrame CLit m final->TripleExprStores graph m->TripleExprStores graph final.
Proof.
 intros Frame[[Bvar Sort Packed]Triples];constructor;[constructor|].
 - unfold BvarExprStore in *;apply read_framed_word_store with(m:=m);[apply constructor_read_frame with(c:=CLit);[discriminate|exact Frame]|exact Bvar].
 - unfold SortStore in *;apply read_framed_word_column with(m:=m).
   + apply constructor_read_frame with(c:=CLit);[discriminate|exact Frame].
   + intro t;apply(frame_arrays _ _ _ _ _ Frame);try discriminate;intro E;apply(f_equal arr)in E;discriminate.
   + exact Sort.
 - intro k;unfold PackedExprStore in *;apply read_framed_packed_store with(m:=m).
   + apply constructor_read_frame with(c:=CLit);[destruct k;discriminate|exact Frame].
   + exact(Packed k).
 - intro k;unfold TripleExprStore in *;apply read_framed_triple_store with(m:=m).
   + apply constructor_read_frame with(c:=CLit);[destruct k;discriminate|exact Frame].
   + exact(Triples k).
Qed.
Theorem literal_constant_store graph m final:ConstructorFrame CLit m final->ConstExprStore graph m->ConstExprStore graph final.
Proof.
 intros Frame Store;apply read_framed_packed_column with(m:=m).
 - apply constructor_read_frame with(c:=CLit);[discriminate|exact Frame].
 - intro t;apply(frame_arrays _ _ _ _ _ Frame);try discriminate;intro E;apply(f_equal arr)in E;discriminate.
 - exact Store.
Qed.
End AguaLFrontLiteralConstructorStores.
Print Assumptions AguaLFrontLiteralConstructorStores.literal_triple_stores.
Print Assumptions AguaLFrontLiteralConstructorStores.literal_constant_store.
