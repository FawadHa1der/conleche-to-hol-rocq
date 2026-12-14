(** Source-only F4: exact name-memo writes affect array146 and its two
    control cells only. The concrete hit/fresh/growth models derive this
    frame; name/pool preservation is a consequence, not a call premise.
    The separate memo-preservation frame never uses walkMemos membership. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceState AguaLCoreGrowth AguaLArenaMemory AguaLArenaWriteRecord
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaSlots
 AguaLArenaGrowthFrame AguaLArenaProtectedMemory AguaLArenaProtectedObservations
 AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameStores
 AguaLArenaNameStringSlices AguaLArenaPool AguaLArenaPoolGrow0
 AguaLArenaPoolAlloc0 AguaLArenaPoolCopy0Loop AguaLArenaPoolCopy0Memory
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoValueWrite
 AguaLArenaMemoFreshMemory AguaLArenaMemoGrowModel AguaLArenaMemoRehashModel AguaLArenaMemoRehashFrame
 AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation AguaLArenaStoreReflag
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoPhysical.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState AguaLCoreGrowth AguaLArenaMemory AguaLArenaWriteRecord
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaSlots
 AguaLArenaGrowthFrame AguaLArenaProtectedMemory AguaLArenaProtectedObservations
 AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameStores
 AguaLArenaNameStringSlices AguaLArenaPool AguaLArenaPoolGrow0
 AguaLArenaPoolAlloc0 AguaLArenaPoolCopy0Loop AguaLArenaPoolCopy0Memory
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoValueWrite
 AguaLArenaMemoFreshMemory AguaLArenaMemoGrowModel AguaLArenaMemoRehashModel AguaLArenaMemoRehashFrame
 AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation AguaLArenaStoreReflag
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoPhysical.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionMemoFrames.

Definition NameMemoWriteFrame := StoreFrame 146 146(W 140).

Lemma name_memo_word_frame m i value :
 NameMemoWriteFrame m(set64 m(tier0 146)i value).
Proof.
 apply(store_frame_tier 146 146(W 140)m 146(W 0)i value);
 [discriminate|discriminate|left;reflexivity].
Qed.
Lemma name_memo_counter_frame m value :
 NameMemoWriteFrame m(set64 m(tier0 1)(add(W 140)(W 1))value).
Proof. apply store_frame_counter;right;reflexivity. Qed.

Theorem name_memo_value_frame m slot value :
 NameMemoWriteFrame m(memoSetValue namePromotionMemoSchema m slot value).
Proof. unfold memoSetValue;apply name_memo_word_frame. Qed.
Theorem name_memo_fresh_frame m slot epoch key1 key2 value count :
 NameMemoWriteFrame m(memoFreshMemory namePromotionMemoSchema m slot epoch key1 key2 value count).
Proof.
 unfold memoFreshMemory,memoFreshHead.
 eapply store_frame_trans;[|apply name_memo_word_frame].
 eapply store_frame_trans;[|apply name_memo_counter_frame].
 eapply store_frame_trans;[|apply name_memo_word_frame].
 eapply store_frame_trans;apply name_memo_word_frame.
Qed.
Lemma name_memo_growth_frame m final :
 GrowthFrame(tier0 146)m final -> NameMemoWriteFrame m final.
Proof.
 intro Frame;constructor.
 - intros a Record Slot Ctl;apply(growth_words _ _ _ Frame).
   intro Same;apply(f_equal arr)in Same;exact(Record Same).
 - intros i C0 C1;unfold readWord;rewrite(growth_words _ _ _ Frame(tier0 1))by discriminate;reflexivity.
 - apply(growth_bytes _ _ _ Frame).
 - apply(growth_globals _ _ _ Frame).
 - apply(growth_sizes _ _ _ Frame).
Qed.
Lemma name_memo_grow_header_frame m epoch base count live :
 NameMemoWriteFrame m(memoGrowMemory namePromotionMemoSchema m epoch base count live).
Proof.
 unfold memoGrowMemory.
 eapply store_frame_trans;[|apply name_memo_counter_frame].
 eapply store_frame_trans;[|apply name_memo_word_frame].
 eapply store_frame_trans;apply name_memo_word_frame.
Qed.
Theorem name_memo_grow_at_frame epoch base count m final moved :
 memoGrowAt namePromotionMemoSchema epoch base count m=Some(final,moved) -> NameMemoWriteFrame m final.
Proof.
 unfold memoGrowAt.
 destruct(eqb(mul count(W 2))(W 0));[discriminate|].
 destruct(U(evalBin BShr(len64 m(tier0(memoArray namePromotionMemoSchema)))(W 2))<?
    U(add(add base count)(mul count(W 2))));[discriminate|].
 destruct(memoRehash(memoArray namePromotionMemoSchema)epoch(add base count)(mul count(W 2))base(W 0)m)
  as[[middle live]|]eqn:Rehash;[|discriminate].
 intro Run;injection Run as Memory Count;subst final moved.
 eapply store_frame_trans;[apply name_memo_growth_frame;exact(memo_rehash_frame _ _ _ _ _ _ _ _ _ Rehash)|].
 apply name_memo_grow_header_frame.
Qed.

Theorem name_memo_store_read_frame c m final :
 NameMemoWriteFrame m final -> StoreReadFrame(constructorSchema c)m final.
Proof.
 intro Frame;constructor.
 - apply(frame_sizes _ _ _ _ _ Frame).
 - apply(frame_control _ _ _ _ _ Frame);intro Same;apply(f_equal U)in Same;vm_compute in Same;discriminate.
 - apply(frame_control _ _ _ _ _ Frame);intro Same;apply(f_equal U)in Same;vm_compute in Same;discriminate.
 - intros t Small;destruct(tier_small_cases t Small)as[-> | ->];unfold count;
   destruct c;apply(frame_control _ _ _ _ _ Frame);intro Same;apply(f_equal U)in Same;vm_compute in Same;discriminate.
 - intro t;split;apply(frame_arrays _ _ _ _ _ Frame);
   try(intro Same;apply(f_equal arr)in Same);destruct c;discriminate.
Qed.
Theorem name_memo_pool_arrays m final : NameMemoWriteFrame m final ->
 words final(tier0 0)=words m(tier0 0) /\
 words final(Tiered 0 true)=words m(Tiered 0 true) /\
 words final(tier0 62)=words m(tier0 62).
Proof. intro Frame;repeat split;apply(frame_arrays _ _ _ _ _ Frame);discriminate. Qed.
Theorem name_memo_pool_fields m final : NameMemoWriteFrame m final ->
 poolTop final=poolTop m /\ poolSavedTop final=poolSavedTop m /\ scratchFlag final=scratchFlag m.
Proof.
 intro Frame;split.
 - apply(frame_control _ _ _ _ _ Frame);intro Same;apply(f_equal U)in Same;vm_compute in Same;discriminate.
 - split.
   + unfold poolSavedTop,readWord;rewrite(proj2(proj2(name_memo_pool_arrays m final Frame)));reflexivity.
   + apply(frame_control _ _ _ _ _ Frame);intro Same;apply(f_equal U)in Same;vm_compute in Same;discriminate.
Qed.
Theorem name_memo_name_stores graph m final : NameMemoWriteFrame m final ->
 NameStores graph m -> NameStores graph final.
Proof.
 intros Frame Stores;destruct(name_memo_pool_arrays m final Frame)as[Low[High Saved]].
 apply(name_stores_read_frame graph m final);
 [apply name_memo_store_read_frame;exact Frame|apply name_memo_store_read_frame;exact Frame|
 apply name_memo_store_read_frame;exact Frame|exact Low|exact High|exact Stores].
Qed.
Theorem name_memo_name_slices m final : NameMemoWriteFrame m final ->
 NameStringSlices m -> NameStringSlices final.
Proof.
 intros Frame Slices t i Tier Inside.
 pose proof(name_memo_store_read_frame CStr m final Frame)as Records.
 destruct(name_memo_pool_fields m final Frame)as[Top[Saved Flag]].
 rewrite(read_frame_count _ _ _ Records t Tier)in Inside.
 rewrite !(read_framed_field _ _ _ t i _ Records).
 apply(proj2(record_slice_congr m final t _ _ Top Saved));apply Slices;assumption.
Qed.
Theorem name_memo_pool_keep m final : NameMemoWriteFrame m final -> PoolSlKeep m final.
Proof.
 intro Frame;destruct(name_memo_pool_arrays m final Frame)as[Low[High SavedArray]].
 destruct(name_memo_pool_fields m final Frame)as[Top[Saved Flag]].
 apply slkeep_pool_frame;assumption.
Qed.
Theorem name_memo_pool_ok m final : NameMemoWriteFrame m final -> PoolOK m -> PoolOK final.
Proof.
 intros Frame Pool;destruct(name_memo_pool_arrays m final Frame)as[Low[High SavedArray]].
 destruct(name_memo_pool_fields m final Frame)as[Top[Saved Flag]].
 unfold PoolOK,poolCapacity;rewrite Low,High,Top,Saved,!(frame_sizes _ _ _ _ _ Frame);exact Pool.
Qed.

(** Reverse direction: name constructors and pool/flag operations retain
    this separately named memo, without alleging it is a walk memo. *)
Theorem name_memo_constructor_frame c m final : ConstructorFrame c m final ->
 MemoFrame namePromotionMemoSchema m final.
Proof.
 intro Frame;split.
 - apply(frame_arrays _ _ _ _ _ Frame);destruct c;discriminate.
 - split.
   + apply(frame_control _ _ _ _ _ Frame);destruct c;intro Same;apply(f_equal U)in Same;vm_compute in Same;discriminate.
   + apply(frame_sizes _ _ _ _ _ Frame).
Qed.
Theorem name_memo_reflag_frame m saved : MemoFrame namePromotionMemoSchema m(reflagMemory m saved).
Proof.
 split.
 - unfold reflagMemory;apply words_set64_other;discriminate.
 - split.
   + unfold reflagMemory;apply read_word_set64_index;intro Same;apply(f_equal U)in Same;vm_compute in Same;discriminate.
   + unfold reflagMemory;apply size_set64.
Qed.
Theorem name_memo_copy_frame m final : PoolCopyFrame m final -> MemoFrame namePromotionMemoSchema m final.
Proof.
 intro Frame;split;[apply(copy_frame_arrays _ _ Frame);discriminate|split].
 - apply(copy_frame_controls _ _ Frame).
 - apply(copy_frame_sizes _ _ Frame).
Qed.
Theorem name_memo_frame_trans m middle final :
 MemoFrame namePromotionMemoSchema m middle -> MemoFrame namePromotionMemoSchema middle final ->
 MemoFrame namePromotionMemoSchema m final.
Proof.
 intros[A[C S]][B[D T]];split;[rewrite B;exact A|split;[rewrite D;exact C|rewrite T;exact S]].
Qed.
Theorem name_memo_top_frame m top : MemoFrame namePromotionMemoSchema m(set64 m(tier0 1)(W 0)top).
Proof.
 split;[apply words_set64_other;discriminate|split].
 - apply read_word_set64_index;intro Same;apply(f_equal U)in Same;vm_compute in Same;discriminate.
 - apply size_set64.
Qed.
Theorem name_memo_alloc0_frame m length : MemoFrame namePromotionMemoSchema m(alloc0Mem m length).
Proof.
 unfold alloc0Mem,alloc0Header;destruct(alloc0Low(poolTop m));[apply name_memo_top_frame|].
 split;[apply words_set64_other;discriminate|split].
 - apply read_word_set64_other;discriminate.
 - apply size_set64.
Qed.
Theorem name_memo_cp0W_frame m q offset length cursor :
 MemoFrame namePromotionMemoSchema m(cp0W m q offset length cursor).
Proof.
 split;[apply cp0W_other;discriminate|split].
 - unfold readWord;rewrite cp0W_other by discriminate;reflexivity.
 - apply cp0W_size.
Qed.
Theorem name_memo_copy0_memory_frame m offset length :
 MemoFrame namePromotionMemoSchema m
  (cp0W(alloc0Mem m length)(alloc0Q m)offset length(W 0)).
Proof. eapply name_memo_frame_trans;[apply name_memo_alloc0_frame|apply name_memo_cp0W_frame]. Qed.

Theorem name_memo_physical_frame m final memo : MemoFrame namePromotionMemoSchema m final ->
 NamePromotionMemoPhysical m memo -> NamePromotionMemoPhysical final memo.
Proof.
 intros Frame Physical;eapply memo_frame_relation;
 [exact Frame|intros w result Reading;exact Reading|exact Physical].
Qed.

End AguaLArenaNamePromotionMemoFrames.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_word_frame.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_counter_frame.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_value_frame.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_fresh_frame.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_growth_frame.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_grow_header_frame.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_grow_at_frame.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_store_read_frame.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_pool_arrays.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_pool_fields.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_name_stores.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_name_slices.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_pool_keep.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_pool_ok.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_constructor_frame.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_reflag_frame.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_copy_frame.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_physical_frame.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_frame_trans.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_top_frame.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_alloc0_frame.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_cp0W_frame.
Print Assumptions AguaLArenaNamePromotionMemoFrames.name_memo_copy0_memory_frame.
