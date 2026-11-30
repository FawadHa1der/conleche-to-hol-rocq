(** Exact allocated triple readback and preservation of the previous
    temporary arena and every unrelated array and control cell. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue AguaLWordStoreFrame
 AguaLTemporaryLevelCode AguaLTemporaryLevelGeometry.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue AguaLWordStoreFrame
 AguaLTemporaryLevelCode AguaLTemporaryLevelGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTemporaryLevelMemory.
Record TemporaryLevelFrame original current:Prop:={
 temporary_level_arrays:WordStoreFrame[1;192]%nat original current;
 temporary_level_control:forall index,index<>W 192->readWord current(tier0 1)index=readWord original(tier0 1)index
}.
Definition TemporaryLevelPrefix original current top:=forall index,U index<U top->readWord current(tier0 192)index=readWord original(tier0 192)index.
Local Opaque U W add set64.
Theorem temporary_level_memory_frame m top tag left right:U top<1099511627776->
 TemporaryLevelFrame m(temporaryLevelMemory m top tag left right)/\TemporaryLevelPrefix m(temporaryLevelMemory m top tag left right)top.
Proof.
 intro Top;split.
 - constructor.
   + unfold temporaryLevelMemory;repeat(eapply word_store_trans;[|apply word_store_write;simpl;auto]);apply word_store_refl.
   + intros index Other;unfold temporaryLevelMemory;rewrite read_word_set64_index by congruence.
     rewrite !read_word_set64_other by discriminate;reflexivity.
 - intros index Before;unfold temporaryLevelMemory;rewrite read_word_set64_other by discriminate.
   assert(First:top<>index)by(intro Same;apply(f_equal U)in Same;lia).
   assert(Second:add top(W 1)<>index)by(intro Same;apply(f_equal U)in Same;rewrite(temporary_offset_add top 1 Top ltac:(lia))in Same;lia).
   assert(Third:add top(W 2)<>index)by(intro Same;apply(f_equal U)in Same;rewrite(temporary_offset_add top 2 Top ltac:(lia))in Same;lia).
   rewrite(read_word_set64_index _ _ _ _ _ Third),(read_word_set64_index _ _ _ _ _ Second),(read_word_set64_index _ _ _ _ _ First);reflexivity.
Qed.
Theorem temporary_level_memory_read m top tag left right:
 U top<1099511627776->bound top(words m(tier0 192))=true->bound(add top(W 1))(words m(tier0 192))=true->
 bound(add top(W 2))(words m(tier0 192))=true->bound(W 192)(words m(tier0 1))=true->
 readWord(temporaryLevelMemory m top tag left right)(tier0 1)(W 192)=add top(W 3)/\
 readWord(temporaryLevelMemory m top tag left right)(tier0 192)top=tag/\
 readWord(temporaryLevelMemory m top tag left right)(tier0 192)(add top(W 1))=left/\
 readWord(temporaryLevelMemory m top tag left right)(tier0 192)(add top(W 2))=right.
Proof.
 intros Top First Second Third Header.
 assert(One:add top(W 1)<>top)by(intro Same;apply(f_equal U)in Same;rewrite(temporary_offset_add top 1 Top ltac:(lia))in Same;lia).
 assert(Two:add top(W 2)<>top)by(intro Same;apply(f_equal U)in Same;rewrite(temporary_offset_add top 2 Top ltac:(lia))in Same;lia).
 assert(Different:add top(W 2)<>add top(W 1))by(intro Same;apply(f_equal U)in Same;rewrite(temporary_offset_add top 1 Top ltac:(lia)),(temporary_offset_add top 2 Top ltac:(lia))in Same;lia).
 unfold temporaryLevelMemory;split.
 - apply read_word_here;unfold bound;rewrite !size_set64;exact Header.
 - split.
   + rewrite read_word_set64_other by discriminate.
     rewrite(read_word_set64_index _ _ _ _ _ Two),(read_word_set64_index _ _ _ _ _ One);apply read_word_here;exact First.
   + split.
     * rewrite read_word_set64_other by discriminate.
       rewrite(read_word_set64_index _ _ _ _ _ Different);apply read_word_here;unfold bound;rewrite size_set64;exact Second.
     * rewrite read_word_set64_other by discriminate.
       apply read_word_here;unfold bound;rewrite !size_set64;exact Third.
Qed.
Theorem temporary_level_frame_trans original middle current:
 TemporaryLevelFrame original middle->TemporaryLevelFrame middle current->TemporaryLevelFrame original current.
Proof.
 intros[A C][B D];constructor;[eapply word_store_trans;eassumption|intros index Other;rewrite D,C by exact Other;reflexivity].
Qed.
Theorem temporary_level_prefix_trans original middle current top later:
 U top<=U later->TemporaryLevelPrefix original middle top->TemporaryLevelPrefix middle current later->TemporaryLevelPrefix original current top.
Proof. intros Bound First Second index Inside;rewrite Second by lia;apply First;exact Inside. Qed.
End AguaLTemporaryLevelMemory.
Print Assumptions AguaLTemporaryLevelMemory.temporary_level_memory_read.
