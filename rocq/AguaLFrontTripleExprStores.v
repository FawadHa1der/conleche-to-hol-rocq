(** Complete stores for all five basic constructors plus let/projection. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaExprGraph
 AguaLArenaTripleExprLayout AguaLArenaExprTripleUpdate AguaLArenaExprPackedUpdate
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaConstructorReadFrame AguaLArenaReadFrameStores
 AguaLArenaSortStoreFrames AguaLFrontBasicExprStores AguaLMetadataFrame AguaLMetadataTripleReadFrame AguaLFrontExprIdFrame AguaLFrontExprIdObserved.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaExprGraph
 AguaLArenaTripleExprLayout AguaLArenaExprTripleUpdate AguaLArenaExprPackedUpdate
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaConstructorReadFrame AguaLArenaReadFrameStores
 AguaLArenaSortStoreFrames AguaLFrontBasicExprStores AguaLMetadataFrame AguaLMetadataTripleReadFrame AguaLFrontExprIdFrame AguaLFrontExprIdObserved.
Unset Implicit Arguments.
Module AguaLFrontTripleExprStores.
Definition TripleExprStore kind graph m:=TripleStore kind m(exprScratchOpen graph)
 (tripleExprRows kind(persistentExprs graph))(tripleExprRows kind(scratchExprs graph)).
Record TripleExprStores graph m:Prop:={
 triple_basic:BasicExprStores graph m;
 triple_stores:forall kind,TripleExprStore kind graph m
}.
Theorem basic_stores_triple kind graph m mf persistent scratch:BasicExprStores graph m->
 ConstructorFrame(tripleExprConstructor kind)m mf->BasicExprStores(exprTripleUpdate kind graph persistent scratch)mf.
Proof.
 intros[Bvar Sort Packed]Frame;constructor.
 - unfold BvarExprStore in *;apply read_framed_word_store with(m:=m).
   + apply constructor_read_frame with(c:=tripleExprConstructor kind);[destruct kind;discriminate|exact Frame].
   + exact Bvar.
 - unfold SortStore in *;apply read_framed_word_column with(m:=m).
   + apply constructor_read_frame with(c:=tripleExprConstructor kind);[destruct kind;discriminate|exact Frame].
   + intro t;apply(frame_arrays _ _ _ _ _ Frame);try(destruct kind;discriminate);intro E;apply(f_equal arr)in E;discriminate.
   + exact Sort.
 - intro other;unfold PackedExprStore in *;apply read_framed_packed_store with(m:=m).
   + apply constructor_read_frame with(c:=tripleExprConstructor kind);[destruct kind,other;discriminate|exact Frame].
   + destruct kind,other;exact(Packed _).
Qed.
Theorem triple_stores_updated kind graph m mf persistent scratch:TripleExprStores graph m->
 ConstructorFrame(tripleExprConstructor kind)m mf->
 TripleStore kind mf(exprScratchOpen graph)persistent scratch->TripleExprStores(exprTripleUpdate kind graph persistent scratch)mf.
Proof.
 intros[Basic Triples]Frame After;constructor.
 - apply basic_stores_triple with(m:=m);assumption.
 - intro other;destruct kind,other;unfold TripleExprStore in *;try exact After;
 apply read_framed_triple_store with(m:=m);
 first[apply constructor_read_frame with(c:=CLet);[discriminate|exact Frame]
 |apply constructor_read_frame with(c:=CProj);[discriminate|exact Frame]|exact(Triples TLet)|exact(Triples TProj)].
Qed.
Theorem triple_stores_metadata kind graph m mf:TripleExprStores graph m->MetadataFrame(tripleMetadataColumn kind)m mf->TripleExprStores graph mf.
Proof.
 intros[[Bvar Sort Packed]Triples]Frame;constructor.
 - constructor.
   + unfold BvarExprStore in *;apply read_framed_word_store with(m:=m);
     [apply triple_metadata_store_frame with(kind:=kind);exact Frame|exact Bvar].
   + unfold SortStore in *;apply read_framed_word_column with(m:=m).
     * apply triple_metadata_store_frame with(kind:=kind);exact Frame.
     * intro t;apply(metadata_words _ _ _ Frame);destruct kind;discriminate.
     * exact Sort.
   + intro other;unfold PackedExprStore in *;apply read_framed_packed_store with(m:=m);
     [apply triple_metadata_store_frame with(kind:=kind);exact Frame|exact(Packed other)].
 - intro other;unfold TripleExprStore in *;apply read_framed_triple_store with(m:=m);
   [apply triple_metadata_store_frame with(kind:=kind);exact Frame|exact(Triples other)].
Qed.
Theorem triple_stores_id graph m mf:TripleExprStores graph m->FrontExprIdFrame m mf->TripleExprStores graph mf.
Proof.
 intros[[Bvar Sort Packed]Triples]Frame;constructor.
 - constructor.
   + unfold BvarExprStore in *;apply read_framed_word_store with(m:=m);[apply front_expr_id_store_frame;exact Frame|exact Bvar].
   + unfold SortStore in *;apply read_framed_word_column with(m:=m).
     * apply front_expr_id_store_frame;exact Frame.
     * intro t;apply(front_expr_id_arrays _ _ Frame);[unfold FrontExprIdArray;cbn[arr tierA];simpl;intuition discriminate|intro E;apply(f_equal arr)in E;discriminate].
     * exact Sort.
   + intro other;unfold PackedExprStore in *;apply read_framed_packed_store with(m:=m);[apply front_expr_id_store_frame;exact Frame|exact(Packed other)].
 - intro other;unfold TripleExprStore in *;apply read_framed_triple_store with(m:=m);[apply front_expr_id_store_frame;exact Frame|exact(Triples other)].
Qed.
End AguaLFrontTripleExprStores.
Print Assumptions AguaLFrontTripleExprStores.triple_stores_updated.
Print Assumptions AguaLFrontTripleExprStores.triple_stores_metadata.
Print Assumptions AguaLFrontTripleExprStores.triple_stores_id.
