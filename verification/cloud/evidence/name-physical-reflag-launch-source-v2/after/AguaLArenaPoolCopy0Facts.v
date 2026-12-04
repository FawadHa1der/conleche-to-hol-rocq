(** Source-only scratch-copy facts from pinned PromoteCopy.copy0_facts.
    Source-high is an explicit upstream premise. Grow0 is derived from the
    ORIGINAL heap: the copy overwrites cells below the allocated heap's new
    saved frontier, so composing a fictitious Grow0 from that heap is invalid.
    The public invoke theorem supplies no growth/keep/payload endpoint premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLCoreGrowth
 AguaLArenaWriteRecord AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolReadback
 AguaLArenaNamePoolBytes AguaLArenaNameStringSlices AguaLArenaHandleBitOps AguaLFrontStrPutPool
 AguaLArenaPoolGrow0 AguaLArenaPoolAlloc0 AguaLArenaPoolCopy0Loop
 AguaLArenaPoolCopy0Memory AguaLArenaPoolCopy0 AguaCheckerSourcePart041.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLCoreGrowth
 AguaLArenaWriteRecord AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolReadback
 AguaLArenaNamePoolBytes AguaLArenaNameStringSlices AguaLArenaHandleBitOps AguaLFrontStrPutPool
 AguaLArenaPoolGrow0 AguaLArenaPoolAlloc0 AguaLArenaPoolCopy0Loop
 AguaLArenaPoolCopy0Memory AguaLArenaPoolCopy0.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPoolCopy0Facts.
Local Opaque word byte U W add.

Definition scratchCopy0 m offset length :=
 cp0W(alloc0Mem m length)(poolSavedTop m)offset length(W 0).
Record ScratchCopy0Result m offset length final : Prop := {
 scratch_copy_growth : PoolGrow0 m final;
 scratch_copy_old_keep : PoolSlKeep m final;
 scratch_copy_pool_ok : PoolOK final;
 scratch_copy_new_slice : RecordSliceLive final(W 0)(poolSavedTop m)length;
 scratch_copy_pointwise : forall k,U k<U length ->
   poolRead final(add(poolSavedTop m)k)=poolRead m(add offset k);
 scratch_copy_words : poolWords final(poolSavedTop m)length=poolWords m offset length;
 scratch_copy_name_bytes : namePoolBytes final(poolSavedTop m)length=namePoolBytes m offset length;
 scratch_copy_byte_arrays : bytes final=bytes m;
 scratch_copy_globals : globals final=globals m;
 scratch_copy_flag : scratchFlag final=scratchFlag m;
 scratch_copy_top : poolTop final=poolTop m
}.

(** The allocation facts here are the already-derived successful allocator
    facts for the fixed alloc0Mem model. They are discharged by the real
    whole-call theorem below, not assumed by its caller. *)
Theorem scratch_copy0_model m offset length :
 PoolOK m -> 1099511627776<=U(poolTop m) ->
 PoolSliceLive m offset length -> 1099511627776<=U offset ->
 PoolAlloc0Facts m length[alloc0Q m](alloc0Mem m length) ->
 ScratchCopy0Result m offset length(scratchCopy0 m offset length).
Proof.
 intros Pool Scratch Live High Facts.
 assert(Point:alloc0Q m=poolSavedTop m).
 { unfold alloc0Q;rewrite(alloc0_scratch_branch m Pool Scratch);reflexivity. }
 destruct(pool_alloc0_geometry m length[alloc0Q m](alloc0Mem m length)
   (pool_ok_small m Pool)Facts)as[Capacity[Unsigned[Persistent Ending]]].
 rewrite Point in Capacity,Unsigned,Persistent,Ending.
 pose proof(proj1(pool_ok_small m Pool))as Small.
 destruct(pool_alloc0_scratch_growth m length[alloc0Q m](alloc0Mem m length)Pool Scratch Facts)
   as[Returned[Allocated[Saved[Bytes[Globals[AllocGrowth[AllocKeep[AllocPool AllocSlice]]]]]]]].
 assert(LowArray:words(alloc0Mem m length)(tier0 0)=words m(tier0 0)).
 { rewrite Allocated;apply words_set64_other;discriminate. }
 assert(HighArray:words(alloc0Mem m length)(Tiered 0 true)=words m(Tiered 0 true)).
 { rewrite Allocated;apply words_set64_other;discriminate. }
 assert(SavedFinal:U(poolSavedTop(scratchCopy0 m offset length))=U(poolSavedTop m)+U length).
 { unfold scratchCopy0,poolSavedTop,readWord;rewrite cp0W_other by discriminate;exact Saved. }
 assert(Growth:PoolGrow0 m(scratchCopy0 m offset length)).
 { constructor.
   - constructor.
     + intros a NotPool NotSaved NotCtl;unfold scratchCopy0.
       rewrite cp0W_other by exact NotPool;rewrite Allocated.
       apply words_set64_other;exact NotSaved.
     + intro i;unfold scratchCopy0,readWord;rewrite cp0W_other by discriminate.
       rewrite Allocated,words_set64_other by discriminate;reflexivity.
     + intro a;unfold scratchCopy0;rewrite cp0W_size,Allocated;apply size_set64.
   - intros k Before;unfold scratchCopy0;rewrite cp0W_old_prefix.
     + rewrite LowArray;reflexivity.
     + rewrite LowArray;exact Capacity.
     + rewrite LowArray;exact Small.
     + pose proof(U_range(poolSavedTop m));lia.
   - rewrite SavedFinal;pose proof(U_range length);lia.
   - rewrite SavedFinal;unfold scratchCopy0;rewrite cp0W_size,LowArray;exact Capacity.
   - exact Scratch. }
 assert(NewSlice:RecordSliceLive(scratchCopy0 m offset length)(W 0)(poolSavedTop m)length).
 { split;[split|intro Zero;exact Persistent].
   - rewrite(grow0_top _ _ Growth);lia.
   - right;right;rewrite SavedFinal;lia. }
 assert(SourceEnd:U offset+U length<2199023255552).
 { pose proof(pool_ok_top m Pool);destruct Live as[Bound Lifetime];lia. }
 assert(Payload:forall k,U k<U length ->
   poolRead(scratchCopy0 m offset length)(add(poolSavedTop m)k)=poolRead m(add offset k)).
 { intros k Inside.
   assert(Address:U(add(poolSavedTop m)k)=U(poolSavedTop m)+U k).
   { rewrite add_unsigned;apply Z.mod_small;pose proof(U_range(poolSavedTop m));pose proof(U_range k);
     unfold wordModulus;lia. }
   rewrite pool_read_low by(rewrite Address;lia);unfold scratchCopy0.
   rewrite cp0W_original_payload.
   - exact(name_pool_read_frame m(alloc0Mem m length)LowArray HighArray(add offset k)).
   - rewrite LowArray;exact Capacity.
   - rewrite LowArray;exact Small.
   - exact High.
   - exact SourceEnd.
   - exact Inside. }
 assert(Words:poolWords(scratchCopy0 m offset length)(poolSavedTop m)length=poolWords m offset length).
 { unfold poolWords;change(W 0)with(W(Z.of_nat 0));rewrite !pool_words_sequence.
   apply map_ext_in;intros k Inside;apply in_seq in Inside.
   assert(K:U(W(Z.of_nat k))=Z.of_nat k).
   { apply word_constant_value;pose proof(U_range length);lia. }
   apply Payload;rewrite K;pose proof(U_range length);lia. }
 constructor.
 - exact Growth.
 - exact(grow0_slkeep m _ Pool Growth).
 - exact(grow0_pool_ok m _ Pool Growth).
 - exact NewSlice.
 - exact Payload.
 - exact Words.
 - rewrite !name_pool_bytes_words,Words;reflexivity.
 - unfold scratchCopy0;rewrite cp0W_bytes;exact Bytes.
 - unfold scratchCopy0;rewrite cp0W_globals;exact Globals.
 - exact(grow0_flag _ _ Growth).
 - exact(grow0_top _ _ Growth).
Qed.

(** Both source execution and all scratch-copy conclusions are derived.
    These initial pool/slice/source-high conditions match copy0_facts. *)
Theorem pool_copy0_literal_scratch p fuel s offset length returned final :
 lookup p "pool_copy0"=Some AguaCheckerSourceFn1314 ->
 lookup p "pool_alloc0"=Some AguaCheckerSourceFn1312 ->
 PoolOK(heap s) -> 1099511627776<=U(poolTop(heap s)) ->
 PoolSliceLive(heap s)offset length -> 1099511627776<=U offset ->
 invoke p(exec p fuel)"pool_copy0"[offset;length]s=Ok(returned,final) ->
 locals final=locals s /\ returned=[poolSavedTop(heap s)] /\
 ScratchCopy0Result(heap s)offset length(heap final).
Proof.
 intros Copy Alloc Pool Scratch Live High Run.
 destruct(pool_copy0_literal_success p fuel s offset length returned final Copy Alloc Run)
   as[Locals[Facts[Returned Memory]]].
 assert(Point:alloc0Q(heap s)=poolSavedTop(heap s)).
 { unfold alloc0Q;rewrite(alloc0_scratch_branch(heap s)Pool Scratch);reflexivity. }
 rewrite Point in Returned,Memory.
 split;[exact Locals|split;[exact Returned|]].
 rewrite Memory;change(ScratchCopy0Result(heap s)offset length(scratchCopy0(heap s)offset length)).
 exact(scratch_copy0_model(heap s)offset length Pool Scratch Live High Facts).
Qed.

(** Direct old-live observation corollary; no preservation oracle premise. *)
Theorem pool_copy0_literal_old_live p fuel s offset length returned final old count :
 lookup p "pool_copy0"=Some AguaCheckerSourceFn1314 ->
 lookup p "pool_alloc0"=Some AguaCheckerSourceFn1312 ->
 PoolOK(heap s) -> 1099511627776<=U(poolTop(heap s)) ->
 PoolSliceLive(heap s)offset length -> 1099511627776<=U offset ->
 invoke p(exec p fuel)"pool_copy0"[offset;length]s=Ok(returned,final) ->
 PoolSliceLive(heap s)old count -> PoolSliceLive(heap final)old count /\
 poolWords(heap final)old count=poolWords(heap s)old count /\
 namePoolBytes(heap final)old count=namePoolBytes(heap s)old count.
Proof.
 intros Copy Alloc Pool Scratch SourceLive High Run Live.
 destruct(pool_copy0_literal_scratch p fuel s offset length returned final
   Copy Alloc Pool Scratch SourceLive High Run)as[Locals[Returned Result]].
 pose proof(scratch_copy_growth _ _ _ _ Result)as Growth.
 split;[exact(grow0_slice _ _ _ _ Growth Live)|split].
 - exact(grow0_live_words _ _ _ _ Pool Growth Live).
 - exact(grow0_live_bytes _ _ _ _ Pool Growth Live).
Qed.

End AguaLArenaPoolCopy0Facts.
Print Assumptions AguaLArenaPoolCopy0Facts.scratch_copy0_model.
Print Assumptions AguaLArenaPoolCopy0Facts.pool_copy0_literal_scratch.
Print Assumptions AguaLArenaPoolCopy0Facts.pool_copy0_literal_old_live.
