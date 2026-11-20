(** Basic constructor updates preserve the let/projection hash tables, so
    the complete seven-constructor store invariant is closed under every line. *)
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaExprGraph
 AguaLArenaExprBvarUpdate AguaLArenaExprSortUpdate AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout
 AguaLArenaProtectedObservations AguaLArenaConstructorReadFrame AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame
 AguaLArenaSortStoreFrames AguaLFrontBasicExprStores AguaLFrontBasicStoreUpdates AguaLFrontTripleExprStores
 AguaLMetadataFrame AguaLMkPackedLayout AguaLMetadataReadFrame AguaLMetadataTripleReadFrame AguaLFrontExprIdFrame.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaExprGraph
 AguaLArenaExprBvarUpdate AguaLArenaExprSortUpdate AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout
 AguaLArenaProtectedObservations AguaLArenaConstructorReadFrame AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame
 AguaLArenaSortStoreFrames AguaLFrontBasicExprStores AguaLFrontBasicStoreUpdates AguaLFrontTripleExprStores
 AguaLMetadataFrame AguaLMkPackedLayout AguaLMetadataReadFrame AguaLMetadataTripleReadFrame AguaLFrontExprIdFrame.
Unset Implicit Arguments.
Module AguaLFrontSevenStoreUpdates.
Definition seven_bvars graph m(Stores:TripleExprStores graph m):=basic_bvars _ _(triple_basic _ _ Stores).
Definition seven_sorts graph m(Stores:TripleExprStores graph m):=basic_sorts _ _(triple_basic _ _ Stores).
Definition seven_packed graph m(Stores:TripleExprStores graph m):=basic_packed _ _(triple_basic _ _ Stores).
Theorem seven_stores_bvar graph m mf persistent scratch:TripleExprStores graph m->ConstructorFrame CBVar m mf->
 BvarExprStore(exprBvarUpdate graph persistent scratch)mf->TripleExprStores(exprBvarUpdate graph persistent scratch)mf.
Proof.
 intros[Basic Triples]Frame After;constructor;[eapply basic_stores_bvar;eassumption|].
 intro kind;unfold TripleExprStore in *;apply read_framed_triple_store with(m:=m).
 - apply constructor_read_frame with(c:=CBVar);[destruct kind;discriminate|exact Frame].
 - destruct kind;exact(Triples _).
Qed.
Theorem seven_stores_sort graph m mf persistent scratch:TripleExprStores graph m->ExtraConstructorFrame CSort 59 m mf->
 SortStore(exprSortUpdate graph persistent scratch)mf->TripleExprStores(exprSortUpdate graph persistent scratch)mf.
Proof.
 intros[Basic Triples]Frame After;constructor;[eapply basic_stores_sort;eassumption|].
 intro kind;unfold TripleExprStore in *;apply read_framed_triple_store with(m:=m).
 - apply extra_store_read_frame with(c:=CSort)(col:=59%nat);try exact Frame;destruct kind;discriminate.
 - destruct kind;exact(Triples _).
Qed.
Theorem seven_stores_packed k graph m mf persistent scratch:TripleExprStores graph m->ConstructorFrame(packedExprConstructor k)m mf->
 PackedExprStore k(exprPackedUpdate k graph persistent scratch)mf->TripleExprStores(exprPackedUpdate k graph persistent scratch)mf.
Proof.
 intros[Basic Triples]Frame After;constructor;[eapply basic_stores_packed;eassumption|].
 intro kind;unfold TripleExprStore in *;apply read_framed_triple_store with(m:=m).
 - apply constructor_read_frame with(c:=packedExprConstructor k);[destruct k,kind;discriminate|exact Frame].
 - destruct k,kind;exact(Triples _).
Qed.
Theorem seven_stores_metadata k graph m mf:TripleExprStores graph m->MetadataFrame(packedMetadataColumn k)m mf->TripleExprStores graph mf.
Proof.
 intros[Basic Triples]Frame;constructor;[eapply basic_stores_metadata;eassumption|].
 intro kind;unfold TripleExprStore in *;apply read_framed_triple_store with(m:=m);[apply packed_metadata_store_frame with(k:=k);exact Frame|exact(Triples kind)].
Qed.
Theorem seven_stores_expr_id graph m mf:FrontExprIdFrame m mf->TripleExprStores graph m->TripleExprStores graph mf.
Proof. intros Frame Store;exact(triple_stores_id graph m mf Store Frame). Qed.
End AguaLFrontSevenStoreUpdates.
Print Assumptions AguaLFrontSevenStoreUpdates.seven_stores_packed.
Print Assumptions AguaLFrontSevenStoreUpdates.seven_stores_metadata.
