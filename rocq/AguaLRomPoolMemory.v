(** Actual plain ROM bytes append to the tagged pool. Range premises are
    the selected-tier bounds extracted from the successful runtime stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLHeapUpdateDomains AguaLArenaMemory AguaLArenaWriteRecord
 AguaLArenaWriteRecordValue AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLArenaPoolPrefix AguaLArenaGrowthFrame
 AguaLFrontCopyReadFrame AguaLFrontPoolPrefixFrame AguaLFrontPoolAppendFrame AguaLFrontPoolRoom AguaLFrontStrPutPool
 AguaLFrontStringWriteFrame AguaLFrontPoolFinish.
Import ListNotations X64Words AguaL AguaLBceState AguaLHeapUpdateDomains AguaLArenaMemory AguaLArenaWriteRecord
 AguaLArenaWriteRecordValue AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLArenaPoolPrefix AguaLArenaGrowthFrame
 AguaLFrontCopyReadFrame AguaLFrontPoolPrefixFrame AguaLFrontPoolAppendFrame AguaLFrontPoolRoom AguaLFrontStrPutPool
 AguaLFrontStringWriteFrame AguaLFrontPoolFinish.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRomPoolMemory.
Definition romPoolCopy m source start count:=copy8w m(tierA 0(poolTier(poolTop m)))(poolIndex(poolTop m))source start(Z.to_nat(U count)).
Definition romPoolMemory m source start count:=set64(romPoolCopy m source start count)(tier0 1)(W 0)(add(poolTop m)count).
Local Opaque word byte U W add poolTier poolIndex.
Theorem rom_pool_copy_growth m source start count:GrowthFrame(tierA 0(poolTier(poolTop m)))m(romPoolCopy m source start count).
Proof.
 pose proof(copy8w_heap_update(Z.to_nat(U count))m(tierA 0(poolTier(poolTop m)))(poolIndex(poolTop m))source start)as Update;constructor.
 - intros a Apart;exact(word_update_other Update Apart).
 - intro a;exact(word_update_bytes Update a).
 - intro g;exact(word_update_globals Update g).
 - intro a;unfold romPoolCopy;apply(proj2(size_copy8w _ _ _ _ _ _)a).
Qed.
Theorem rom_pool_write_frame m source start count:StringWriteFrame m(romPoolMemory m source start count).
Proof.
 pose proof(rom_pool_copy_growth m source start count)as Frame;unfold romPoolMemory;constructor.
 - intro a;cbn[set64 bytes];exact(growth_bytes _ _ _ Frame a).
 - intro g;cbn[set64 globals];exact(growth_globals _ _ _ Frame g).
 - intro a;rewrite size_set64;exact(growth_sizes _ _ _ Frame a).
 - intros a Pool Control;rewrite words_set64_other by exact Control;apply(growth_words _ _ _ Frame).
   intro Same;apply(f_equal arr)in Same;apply Pool;exact Same.
 - intros i Outside;rewrite read_word_set64_index by congruence;unfold readWord;
   rewrite(growth_words _ _ _ Frame);[reflexivity|intro Same;apply(f_equal arr)in Same;discriminate].
Qed.
Theorem rom_pool_top m source start count:PoolOK m->poolTop(romPoolMemory m source start count)=add(poolTop m)count.
Proof.
 intro OK;unfold romPoolMemory;unfold poolTop at 1;apply read_word_here.
 unfold bound;rewrite zero_unsigned,(growth_sizes _ _ _(rom_pool_copy_growth m source start count)).
 apply Z.ltb_lt;exact(proj1 OK).
Qed.
Theorem rom_pool_prefix m source start count:PoolOK m->PoolRoom m(poolTop m)count->
 PoolPrefixAgree m(romPoolMemory m source start count)(poolTop m).
Proof.
 intros OK Room address Before;unfold romPoolMemory;rewrite pool_read_control.
 assert(Prefix:PoolPrefixAgree m(romPoolCopy m source start count)(poolTop m)).
 { apply pool_prefix_from_tier;[exact(pool_ok_top m OK)|apply rom_pool_copy_growth|].
   intros x Below;unfold romPoolCopy;apply copy8w_read_frame;[|left;exact Below].
   rewrite Z2Nat.id by exact(proj1(U_range count)).
   pose proof(pool_room_small m(poolTop m)count(pool_ok_small m OK)Room);unfold wordModulus;lia. }
 exact(Prefix address Before).
Qed.
Theorem rom_pool_allocation m source start count:PoolOK m->PoolRoom m(poolTop m)count->
 StringWriteFrame m(romPoolMemory m source start count)/\
 PoolPrefixAgree m(romPoolMemory m source start count)(poolTop m)/\
 poolTop(romPoolMemory m source start count)=add(poolTop m)count/\
 U(poolTop(romPoolMemory m source start count))=U(poolTop m)+U count/\PoolOK(romPoolMemory m source start count).
Proof.
 intros OK Room;split;[apply rom_pool_write_frame|split;[apply rom_pool_prefix;assumption|split;[apply rom_pool_top;exact OK|split]]].
 - rewrite rom_pool_top by exact OK;apply pool_slice_add_unsigned;exact(pool_room_small m(poolTop m)count(pool_ok_small m OK)Room).
 - apply(pool_ok_append m _ count OK);[apply rom_pool_write_frame|apply rom_pool_top;exact OK|exact Room].
Qed.
End AguaLRomPoolMemory.
Print Assumptions AguaLRomPoolMemory.rom_pool_allocation.
