(** Columns 45/46 and read-based preservation of the exact triple store. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
 AguaLArenaPairFields AguaLArenaPool AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprReadFrame
 AguaLArenaTripleExprLayout AguaLMetadataFrame AguaLMetadataReadFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
 AguaLArenaPairFields AguaLArenaPool AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprReadFrame
 AguaLArenaTripleExprLayout AguaLMetadataFrame AguaLMetadataReadFrame.
Unset Implicit Arguments.
Module AguaLMetadataTripleReadFrame.
Definition tripleMetadataColumn kind:=match kind with TLet=>45%nat|TProj=>46%nat end.
Theorem triple_metadata_store_frame kind c m mf:MetadataFrame(tripleMetadataColumn kind)m mf->StoreReadFrame(constructorSchema c)m mf.
Proof.
 intro Frame;apply metadata_store_read_frame with(column:=tripleMetadataColumn kind);try exact Frame;destruct kind;destruct c;discriminate.
Qed.
Theorem triple_metadata_pool kind m mf:MetadataFrame(tripleMetadataColumn kind)m mf->forall address,poolRead mf address=poolRead m address.
Proof.
 intros Frame address;unfold poolRead,readWord;rewrite(metadata_words _ _ _ Frame(tierA 0(poolTier address)));[reflexivity|destruct kind;discriminate].
Qed.
Theorem triple_metadata_expr kind graph m mf:MetadataFrame(tripleMetadataColumn kind)m mf->ExprObserved graph m->ExprObserved graph mf.
Proof.
 intros Frame Before;apply expr_observed_read_frame with(m:=m).
 - intro c;apply triple_metadata_store_frame with(kind:=kind);exact Frame.
 - apply triple_metadata_pool with(kind:=kind);exact Frame.
 - exact Before.
Qed.
Theorem read_framed_triple_store kind m mf on persistent scratch:StoreReadFrame(constructorSchema(tripleExprConstructor kind))m mf->
 TripleStore kind m on persistent scratch->TripleStore kind mf on persistent scratch.
Proof.
 intros Obs Store;eapply read_framed_store;[exact Obs| | | |exact Store].
 - intros t i key;destruct kind;unfold TripleRecord,tripleFirst,tripleSecond,tripleThird;cbn[tripleExprConstructor]in *;
 unfold packedFieldLow,packedFieldHigh;rewrite !(read_framed_field _ m mf t i _ Obs);auto.
 - intros t i;destruct kind;unfold tripleHash,tripleFirst,tripleSecond,tripleThird;cbn[tripleExprConstructor]in *;
 unfold packedFieldLow,packedFieldHigh;rewrite !(read_framed_field _ m mf t i _ Obs);reflexivity.
 - intros t i key;destruct kind;unfold tripleHash,tripleFirst,tripleSecond,tripleThird;cbn[tripleExprConstructor]in *;
 unfold packedFieldLow,packedFieldHigh;rewrite !(read_framed_field _ m mf t i _ Obs);auto.
Qed.
End AguaLMetadataTripleReadFrame.
Print Assumptions AguaLMetadataTripleReadFrame.read_framed_triple_store.
Print Assumptions AguaLMetadataTripleReadFrame.triple_metadata_expr.
