(** Actual pool-word representation of a valid source string component.
    StringQuery includes the genuine SliceOK lifetime condition and exact
    encoded bytes in the input memory. It is not a post-store/readback
    oracle. The byte-to-word roundtrip uses the proved UTF-8 byte bound.

    Physical hash equations refer only to the actual pool/FNV definitions.
    No equation concerns the opaque NameHashPrimitives.nameStringHash. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import StringStorage X64Words AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLCoreGrowth AguaLArenaPoolReadback AguaLArenaPoolPrefix
 AguaLArenaPoolHash AguaLArenaNamePoolBytes AguaLArenaNameStringHash
 AguaLArenaNamePhysical AguaLArenaNameStringRecord AguaLArenaNameStringSlices
 AguaLArenaTypedNameStringBytes.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLCoreGrowth AguaLArenaPoolReadback AguaLArenaPoolPrefix AguaLArenaPoolHash AguaLArenaNamePoolBytes
 AguaLArenaNameStringHash AguaLArenaNamePhysical AguaLArenaNameStringRecord
 AguaLArenaNameStringSlices AguaLArenaTypedNameStringBytes.
Unset Implicit Arguments.
Module AguaLTypedNameStringQuery.
Local Opaque U W.

Theorem string_pool_words_iff m offset length payload : StringStorage.Valid payload ->
 (poolWords m offset length=nameStringWords payload <->
  namePoolBytes m offset length=payload).
Proof.
 intro Valid;split.
 - intro Words;rewrite name_pool_bytes_words.
   change(nameStringWordBytes(poolWords m offset length)=payload).
   rewrite Words;exact(valid_string_words_roundtrip payload Valid).
 - intro Bytes;rewrite <-name_pool_component_words,Bytes;reflexivity.
Qed.

Definition StringQuery m offset length payload : Prop :=
 PoolSliceLive m offset length /\ StringStorage.Valid payload /\
 poolWords m offset length=nameStringWords payload.

Theorem string_query_bytes m offset length payload : StringQuery m offset length payload ->
 namePoolBytes m offset length=payload.
Proof.
 intros[Slice[Valid Words]];apply(proj1(string_pool_words_iff m offset length payload Valid));exact Words.
Qed.

Theorem string_query_iff m offset length payload :
 StringQuery m offset length payload <->
 PoolSliceLive m offset length /\ StringStorage.Valid payload /\ namePoolBytes m offset length=payload.
Proof.
 unfold StringQuery;split.
 - intros[Slice[Valid Words]];split;[exact Slice|split;[exact Valid|]].
   apply(proj1(string_pool_words_iff m offset length payload Valid));exact Words.
 - intros[Slice[Valid Bytes]];split;[exact Slice|split;[exact Valid|]].
   apply(proj2(string_pool_words_iff m offset length payload Valid));exact Bytes.
Qed.

Theorem string_query_actual_hash m pre offset length payload :
 StringQuery m offset length payload ->
 AguaLArenaNameStringHash.nameStringHash pre payload=
 poolHashStep(poolHash m offset length)pre.
Proof.
 intro Query;rewrite <-(string_query_bytes m offset length payload Query).
 apply name_string_hash_slice.
Qed.

Theorem source_string_record_query m t i parent payload :
 SourceStringRecord m t i parent payload ->
 StringQuery m(field(constructorSchema CStr)m t i(W 1))
  (field(constructorSchema CStr)m t i(W 2))payload /\
 field(constructorSchema CStr)m t i(W 0)=encode parent /\
 field(constructorSchema CStr)m t i(W 3)=
  AguaLArenaNameStringHash.nameStringHash(encode parent)payload.
Proof.
 intros[[[Parent Bytes]Hash][[Slice Persistent]Valid]].
 cbn[fst snd]in Parent,Bytes,Hash.
 split;[apply(proj2(string_query_iff m _ _ payload));split;[exact Slice|split;assumption]|].
 split;assumption.
Qed.

End AguaLTypedNameStringQuery.
Print Assumptions AguaLTypedNameStringQuery.string_pool_words_iff.
Print Assumptions AguaLTypedNameStringQuery.string_query_actual_hash.
Print Assumptions AguaLTypedNameStringQuery.source_string_record_query.
