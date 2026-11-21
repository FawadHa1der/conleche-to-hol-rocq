(** A checked field write inside an allocated workspace block leaves its
    header, block ownership, other fields and all earlier allocations intact. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveWorkBlockWrite.
Local Opaque U W add.
Theorem work_block_field_write m array base size offset value:
 WorkReady m array->WorkBlock m array base size->U offset<U size->
 let final:=set64 m(tier0 array)(add base offset)value in
 WorkReady final array/\WorkBlock final array base size/\
 readWord final(tier0 array)(W 0)=readWord m(tier0 array)(W 0)/\
 readWord final(tier0 array)(add base offset)=value/\WordStoreFrame[array]m final.
Proof.
 intros Ready Block Offset final.
 destruct(work_block_address m array base size offset Ready Block Offset)as[Address[Positive Bound]].
 assert(Header:readWord final(tier0 array)(W 0)=readWord m(tier0 array)(W 0)).
 { apply read_word_set64_index;intro Same;apply(f_equal U)in Same;change(U(W 0))with 0 in Same;lia. }
 split.
 - unfold WorkReady,WorkSmall;rewrite Header;unfold final;rewrite size_set64;exact Ready.
 - split;[unfold WorkBlock;rewrite Header;exact Block|].
   split;[exact Header|split;[apply read_word_here;exact Bound|apply word_store_write;left;reflexivity]].
Qed.
Theorem work_block_field_prefix m array base size offset value top:
 WorkReady m array->WorkBlock m array base size->U offset<U size->U top<U base->
 WorkPrefix m(set64 m(tier0 array)(add base offset)value)array top.
Proof.
 intros Ready Block Offset Before i Inside;apply read_word_set64_index.
 pose proof(proj1(work_block_address m array base size offset Ready Block Offset))as Address.
 intro Same;apply(f_equal U)in Same;pose proof(U_range offset);lia.
Qed.
Theorem work_block_field_other m array base size offset value other:
 WorkReady m array->WorkBlock m array base size->U offset<U size->U other<U size->offset<>other->
 readWord(set64 m(tier0 array)(add base offset)value)(tier0 array)(add base other)=readWord m(tier0 array)(add base other).
Proof.
 intros Ready Block Offset Other Different;apply read_word_set64_index.
 exact(work_block_fields_distinct m array base size offset other Ready Block Offset Other Different).
Qed.
Theorem work_block_field_outside m array base size offset value index:
 WorkReady m array->WorkBlock m array base size->U offset<U size->
 (U index<U base\/U base+U size<=U index)->
 readWord(set64 m(tier0 array)(add base offset)value)(tier0 array)index=readWord m(tier0 array)index.
Proof.
 intros Ready Block Offset Outside;apply read_word_set64_index.
 pose proof(proj1(work_block_address m array base size offset Ready Block Offset))as Address.
 intro Same;apply(f_equal U)in Same;pose proof(U_range offset);destruct Outside;lia.
Qed.
End AguaLFrontInductiveWorkBlockWrite.
Print Assumptions AguaLFrontInductiveWorkBlockWrite.work_block_field_write.
