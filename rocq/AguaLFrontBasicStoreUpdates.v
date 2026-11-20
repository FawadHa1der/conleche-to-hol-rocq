(** Complete stores for mixed basic expression lines, preserving the other
    hash tables as well as their physical record observations. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaExprGraph
 AguaLArenaExprBvarUpdate AguaLArenaExprSortUpdate AguaLArenaExprPackedUpdate
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaConstructorReadFrame
 AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLArenaReadFrameStores
 AguaLArenaSortStoreFrames AguaLFrontBasicExprStores AguaLMetadataFrame AguaLMetadataReadFrame AguaLMkPackedLayout.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaExprGraph
 AguaLArenaExprBvarUpdate AguaLArenaExprSortUpdate AguaLArenaExprPackedUpdate
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaConstructorReadFrame
 AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLArenaReadFrameStores
 AguaLArenaSortStoreFrames AguaLFrontBasicExprStores AguaLMetadataFrame AguaLMetadataReadFrame AguaLMkPackedLayout.
Unset Implicit Arguments.
Module AguaLFrontBasicStoreUpdates.
Theorem basic_stores_bvar graph m mf persistent scratch:
 BasicExprStores graph m->ConstructorFrame CBVar m mf->
 BvarExprStore(exprBvarUpdate graph persistent scratch)mf->
 BasicExprStores(exprBvarUpdate graph persistent scratch)mf.
Proof.
 intros[Bvar Sort Packed]Frame After;constructor;[exact After| |].
 - unfold SortStore in *;apply read_framed_word_column with(m:=m).
   + apply constructor_read_frame with(c:=CBVar);[discriminate|exact Frame].
   + intro t;apply(frame_arrays _ _ _ _ _ Frame);try discriminate;intro E;apply(f_equal arr)in E;discriminate.
   + exact Sort.
 - intro k;unfold PackedExprStore in *;apply read_framed_packed_store with(m:=m).
   + apply constructor_read_frame with(c:=CBVar);[destruct k;discriminate|exact Frame].
   + destruct k;exact(Packed _).
Qed.
Theorem basic_stores_sort graph m mf persistent scratch:
 BasicExprStores graph m->ExtraConstructorFrame CSort 59 m mf->
 SortStore(exprSortUpdate graph persistent scratch)mf->
 BasicExprStores(exprSortUpdate graph persistent scratch)mf.
Proof.
 intros[Bvar Sort Packed]Frame After;constructor;[|exact After|].
 - unfold BvarExprStore in *;apply read_framed_word_store with(m:=m).
   + apply extra_store_read_frame with(c:=CSort)(col:=59%nat);try discriminate;exact Frame.
   + exact Bvar.
 - intro k;unfold PackedExprStore in *;apply read_framed_packed_store with(m:=m).
   + apply extra_store_read_frame with(c:=CSort)(col:=59%nat);try(exact Frame);destruct k;discriminate.
   + destruct k;exact(Packed _).
Qed.
Theorem basic_stores_packed k graph m mf persistent scratch:
 BasicExprStores graph m->ConstructorFrame(packedExprConstructor k)m mf->
 PackedExprStore k(exprPackedUpdate k graph persistent scratch)mf->
 BasicExprStores(exprPackedUpdate k graph persistent scratch)mf.
Proof.
 intros[Bvar Sort Packed]Frame After;constructor.
 - unfold BvarExprStore in *;apply read_framed_word_store with(m:=m).
   + apply constructor_read_frame with(c:=packedExprConstructor k);[destruct k;discriminate|exact Frame].
   + exact Bvar.
 - unfold SortStore in *;apply read_framed_word_column with(m:=m).
   + apply constructor_read_frame with(c:=packedExprConstructor k);[destruct k;discriminate|exact Frame].
   + intro t;apply(frame_arrays _ _ _ _ _ Frame);try(destruct k;discriminate);intro E;apply(f_equal arr)in E;discriminate.
   + exact Sort.
 - intro other;destruct k,other;try exact After;unfold PackedExprStore in *;
   apply read_framed_packed_store with(m:=m);
   first[apply constructor_read_frame with(c:=CApp);[discriminate|exact Frame]
        |apply constructor_read_frame with(c:=CLam);[discriminate|exact Frame]
        |apply constructor_read_frame with(c:=CForall);[discriminate|exact Frame]
        |exact(Packed PApp)|exact(Packed PLam)|exact(Packed PForall)].
Qed.
Theorem basic_stores_metadata k graph m mf:
 BasicExprStores graph m->MetadataFrame(packedMetadataColumn k)m mf->BasicExprStores graph mf.
Proof.
 intros[Bvar Sort Packed]Frame;constructor.
 - unfold BvarExprStore in *;apply read_framed_word_store with(m:=m);
   [apply packed_metadata_store_frame with(k:=k);exact Frame|exact Bvar].
 - unfold SortStore in *;apply read_framed_word_column with(m:=m).
   + apply packed_metadata_store_frame with(k:=k);exact Frame.
   + intro t;apply(metadata_words _ _ _ Frame);destruct k;discriminate.
   + exact Sort.
 - intro other;unfold PackedExprStore in *;apply read_framed_packed_store with(m:=m);
   [apply packed_metadata_store_frame with(k:=k);exact Frame|exact(Packed other)].
Qed.
End AguaLFrontBasicStoreUpdates.
Print Assumptions AguaLFrontBasicStoreUpdates.basic_stores_packed.
Print Assumptions AguaLFrontBasicStoreUpdates.basic_stores_metadata.
