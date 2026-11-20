(** The packed wrappers' metadata columns are disjoint from every constructor
    record, hash slot, control word and pool word. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
 AguaLArenaPool AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprReadFrame
 AguaLArenaExprPackedUpdate AguaLMkPackedLayout AguaLMetadataFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
 AguaLArenaPool AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprReadFrame
 AguaLArenaExprPackedUpdate AguaLMkPackedLayout AguaLMetadataFrame.
Unset Implicit Arguments.
Module AguaLMetadataReadFrame.
Theorem metadata_store_read_frame column c m mf:
 column<>1%nat->column<>recordArray(constructorSchema c)->column<>slotArray(constructorSchema c)->
 MetadataFrame column m mf->StoreReadFrame(constructorSchema c)m mf.
Proof.
 intros Control Record Slot Frame.
 assert(Ctl:words mf(tier0 1)=words m(tier0 1))by(apply(metadata_words _ _ _ Frame);cbn[arr tier0];congruence).
 constructor.
 - apply(metadata_sizes _ _ _ Frame).
 - unfold readWord;rewrite Ctl;reflexivity.
 - unfold readWord;rewrite Ctl;reflexivity.
 - intros t Tier;unfold count,readWord;rewrite Ctl;reflexivity.
 - intro t;split;apply(metadata_words _ _ _ Frame);cbn[arr tierA];congruence.
Qed.
Theorem packed_metadata_store_frame k c m mf:
 MetadataFrame(packedMetadataColumn k)m mf->StoreReadFrame(constructorSchema c)m mf.
Proof.
 intro Frame;apply metadata_store_read_frame with(column:=packedMetadataColumn k);
 try exact Frame;destruct k;destruct c;discriminate.
Qed.
Theorem packed_metadata_pool k m mf:MetadataFrame(packedMetadataColumn k)m mf->
 forall address,poolRead mf address=poolRead m address.
Proof.
 intros Frame address;unfold poolRead,readWord;rewrite(metadata_words _ _ _ Frame(tierA 0(poolTier address)));[reflexivity|destruct k;discriminate].
Qed.
Theorem packed_metadata_expr k graph m mf:MetadataFrame(packedMetadataColumn k)m mf->ExprObserved graph m->ExprObserved graph mf.
Proof.
 intros Frame Before;apply expr_observed_read_frame with(m:=m).
 - intro c;apply packed_metadata_store_frame with(k:=k);exact Frame.
 - apply packed_metadata_pool with(k:=k);exact Frame.
 - exact Before.
Qed.
End AguaLMetadataReadFrame.
Print Assumptions AguaLMetadataReadFrame.packed_metadata_expr.
