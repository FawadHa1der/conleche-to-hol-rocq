(** A temporary level handle owns exactly one allocated three-word record.
    Both its encoding and its visibility follow from the real allocator. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLTemporaryLevelCode AguaLTemporaryLevelAllocation AguaLTemporaryLevelGeometry AguaLTemporaryLevelMemory.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLTemporaryLevelCode AguaLTemporaryLevelAllocation AguaLTemporaryLevelGeometry AguaLTemporaryLevelMemory.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTemporaryLevelRecord.
Definition TemporaryLevelRecord m handle tag left right:=exists top,
 U top<1099511627776/\handle=add top(W 4294967296)/\U(add top(W 3))<=U(readWord m(tier0 1)(W 192))/\
 readWord m(tier0 192)top=tag/\readWord m(tier0 192)(add top(W 1))=left/\readWord m(tier0 192)(add top(W 2))=right.
Local Opaque U W add exec invoke.
Theorem temporary_level_allocated p fuel s tag left right returned final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->
 invoke p(exec p fuel)"lh_mk"[tag;left;right]s=Ok(returned,final)->
 locals final=locals s/\TemporaryLevelFrame(heap s)(heap final)/\
 TemporaryLevelPrefix(heap s)(heap final)(readWord(heap s)(tier0 1)(W 192))/\
 U(readWord(heap final)(tier0 1)(W 192))=U(readWord(heap s)(tier0 1)(W 192))+3/\
 exists handle,returned=[handle]/\TemporaryLevelRecord(heap final)handle tag left right.
Proof.
 intros Lookup Run;destruct(temporary_level_allocate p fuel s tag left right returned final Lookup Run)
 as[Locals[top[Returned[Read[Small[Room[First[Second[Third[Header Memory]]]]]]]]]].
 pose proof(temporary_offset_bound top Small)as Bound.
 pose proof(front_id_ld64 _ _ _ _ Read)as Top.
 destruct(temporary_level_memory_frame(heap s)top tag left right Bound)as[Frame Prefix].
 destruct(temporary_level_memory_read(heap s)top tag left right Bound First Second Third Header)as[Count[Tag[Left Right]]].
 rewrite <-Memory in Frame,Prefix,Count,Tag,Left,Right.
 split;[exact Locals|split;[exact Frame|split;[rewrite Top;exact Prefix|split]]].
 - rewrite Count,Top;apply temporary_offset_add;[exact Bound|lia].
 - exists(add top(W 4294967296));split;[exact Returned|exists top;split;[exact Bound|split;[reflexivity|split;[rewrite Count;lia|auto]]]].
Qed.
Theorem temporary_level_record_retained original current header handle tag left right:
 header=readWord original(tier0 1)(W 192)->
 U header<=U(readWord current(tier0 1)(W 192))->TemporaryLevelPrefix original current header->
 TemporaryLevelRecord original handle tag left right->TemporaryLevelRecord current handle tag left right.
Proof.
 intros Header Growth Prefix[top[Bound[Handle[Inside[Tag[Left Right]]]]]];exists top;split;[exact Bound|split;[exact Handle|split;[rewrite <-Header in Inside;lia|]]].
 assert(Top:U top<U header)by(rewrite <-Header,(temporary_offset_add top 3 Bound ltac:(lia))in Inside;lia).
 assert(One:U(add top(W 1))<U header)by(rewrite <-Header,(temporary_offset_add top 3 Bound ltac:(lia))in Inside;rewrite(temporary_offset_add top 1 Bound ltac:(lia));lia).
 assert(Two:U(add top(W 2))<U header)by(rewrite <-Header,(temporary_offset_add top 3 Bound ltac:(lia))in Inside;rewrite(temporary_offset_add top 2 Bound ltac:(lia));lia).
 rewrite(Prefix top Top),(Prefix(add top(W 1))One),(Prefix(add top(W 2))Two);auto.
Qed.
End AguaLTemporaryLevelRecord.
Print Assumptions AguaLTemporaryLevelRecord.temporary_level_allocated.
