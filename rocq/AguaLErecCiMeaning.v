(** Source-only draft outside the frozen enclosing-call packet. Compose
    both actual allocations, the actual parameter copy and all eight record
    writes; derive that the new record ends at the new allocation frontier. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaLBceFacts.
From ConLeche Require Import AguaLBcePostContract.
From ConLeche Require Import AguaLBcePost.
From ConLeche Require Import AguaLFrontIdGet.
From ConLeche Require Import AguaLErecAlloc.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLDlpCopy.
From ConLeche Require Import AguaLDlpCopyWords.
From ConLeche Require Import AguaLErecWritePrefix.
From ConLeche Require Import AguaLErecAllocCopy.
From ConLeche Require Import AguaLErecInitializedPool.
From ConLeche Require Import AguaLErecCiCode.
From ConLeche Require Import AguaLErecCiEntry.
From ConLeche Require Import AguaLErecCiWrites.
From ConLeche Require Import AguaLErecCiFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAbiLayout AguaLAbiInitialHeap
 AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLFrontIdGet AguaLErecAlloc
 AguaLErecAllocMeaning AguaLDlpCopy AguaLDlpCopyWords AguaLErecWritePrefix AguaLErecAllocCopy
 AguaLErecInitializedPool AguaLErecCiCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecCiMeaning.
Local Opaque U W add readWord set64.
Theorem loaded p initFuel initName initArgs table input pins mode modeValue initialLocals initValues
 fuel name allocName copyName index kind s values final :
 abiTabOk table=true ->
 invoke p(exec p initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s)->
 lookup p name=Some(ciFunction allocName copyName)->
 lookup p allocName=Some allocFunction ->lookup p copyName=Some(copyFunction copyName)->
 invoke p(exec p fuel)name[index;kind]s=Ok(values,final)->
 exists lo amount base pointer copiedMemory,
 lo=readWord(heap s)(tier0 67)(add(W 3)(mul(W 8)index))/\
 amount=readWord(heap s)(tier0 67)(add(W 4)(mul(W 8)index))/\
 base=readWord(heap s)(tier0 1)(W 129)/\values=[pointer]/\
 copiedMemory=writeWords(allocated(heap s)base amount)base
  (sourceWords(heap s)(add(W 1)lo)(Z.to_nat(U amount)))/\
 heap final=AguaLErecCiWrites.ciMemory(allocated copiedMemory pointer(W 8))pointer index kind base amount/\
 U pointer=U base+U amount/\
 U pointer+8<=Z.of_nat(List.length(words(heap s)(tier0 136)))/\
 U(readWord(heap final)(tier0 1)(W 129))=U pointer+8/\
 (forall query,U query<U base->readWord(heap final)(tier0 136)query=readWord(heap s)(tier0 136)query).
Proof.
 intros Checked Initialized Lookup AllocLookup CopyLookup Run.
 pose proof(loaded_call_pool table input pins mode modeValue p initFuel initName initArgs
  initialLocals initValues s Checked Initialized)as Small.
 destruct(AguaLErecCiEntry.execution p fuel name allocName copyName index kind s values final Lookup Run)
  as(k & lo & amount & allocation & first & copied & second & record & third & signal & last &
   Fuel & Lo & Amount & Allocate & Copy & Record & Writes & Values & Final).
 destruct(AguaLErecAllocMeaning.meaning p k allocName(ciEntry s index kind lo amount)
  amount allocation first AllocLookup Small Allocate)as[FirstLocals[base[Allocation First]]].
 cbn[ciEntry setLoc heap]in First.
 destruct First as(Base & FirstHeap & FirstRoom & FirstTop & FirstPool & FirstFrame & FirstBytes & FirstGlobals).
 rewrite Allocation in Copy;cbn[hd]in Copy.
 destruct(execution_words p k copyName(setLocs first[4%nat][base])base(add(W 1)lo)amount
  copied second CopyLookup Copy)as[Copied[SecondLocals SecondHeap]].
 cbn[setLocs setLoc heap]in SecondHeap.
 assert(CopiedHeap:heap second=writeWords(allocated(heap s)base amount)base
  (sourceWords(heap s)(add(W 1)lo)(Z.to_nat(U amount)))).
 { rewrite SecondHeap,FirstHeap,allocated_source_words;reflexivity. }
 pose proof(call_pool p k allocName[amount](ciEntry s index kind lo amount)allocation first Allocate Small)as SmallFirst.
 pose proof(call_pool p k copyName[base;add(W 1)lo;amount](setLocs first[4%nat][base])copied second Copy SmallFirst)as SmallSecond.
 destruct(AguaLErecAllocMeaning.meaning p k allocName(setLocs second[5%nat]copied)
  (W 8)record third AllocLookup SmallSecond Record)as[ThirdLocals[pointer[RecordValues Third]]].
 cbn[setLocs setLoc heap]in Third.
 destruct Third as(Pointer & ThirdHeap & ThirdRoom & ThirdTop & ThirdPool & ThirdFrame & ThirdBytes & ThirdGlobals).
 assert(PointerValue:U pointer=U base+U amount).
 { rewrite Pointer,(executed_copy_frame p k copyName(setLocs first[4%nat][base])base(add(W 1)lo)amount
    copied second(tier0 1)(W 129)CopyLookup Copy ltac:(discriminate));exact FirstTop. }
 pose proof(proj2(@invoke_sizes p(exec p k)copyName[base;add(W 1)lo;amount]copied
  (setLocs first[4%nat][base])second(fsound_exec p k)Copy))as Sizes.
 destruct Sizes as[ByteSizes WordSizes].
 assert(PoolLength:List.length(words(heap second)(tier0 136))=List.length(words(heap s)(tier0 136))).
 { rewrite WordSizes;cbn[setLocs setLoc heap];rewrite FirstPool;reflexivity. }
 change(U(W 8))with 8 in ThirdRoom,ThirdTop.
 assert(TotalRoom:U base+U amount+8<=Z.of_nat(List.length(words(heap s)(tier0 136)))).
 { rewrite PointerValue,PoolLength in ThirdRoom;exact ThirdRoom. }
 assert(Prefix:forall query,U query<U base->
  readWord(heap third)(tier0 136)query=readWord(heap s)(tier0 136)query).
 { intros query Earlier;rewrite(ThirdFrame(tier0 136)query ltac:(left;discriminate)).
   rewrite(executed_copy_prefix p k copyName(setLocs first[4%nat][base])base(add(W 1)lo)amount
    copied second query CopyLookup Copy).
   - cbn[setLocs setLoc heap];apply FirstFrame;left;discriminate.
   - unfold PoolSmall in Small;lia.
   - exact Earlier. }
 rewrite RecordValues in Writes.
 set(suffix:=setLocs third[6%nat][pointer]).
 assert(Loc0:locals suffix 0%nat=index).
 { unfold suffix;cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite ThirdLocals;
   cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite SecondLocals;
   cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite FirstLocals;reflexivity. }
 assert(Loc1:locals suffix 1%nat=kind).
 { unfold suffix;cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite ThirdLocals;
   cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite SecondLocals;
   cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite FirstLocals;reflexivity. }
 assert(Loc3:locals suffix 3%nat=amount).
 { unfold suffix;cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite ThirdLocals;
   cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite SecondLocals;
   cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite FirstLocals;reflexivity. }
 assert(Loc4:locals suffix 4%nat=base).
 { unfold suffix;cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite ThirdLocals;
   cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite SecondLocals;reflexivity. }
 assert(Loc6:locals suffix 6%nat=pointer)by reflexivity.
 destruct(AguaLErecCiWrites.execution p(exec p k)suffix index kind base amount pointer signal last
  Loc0 Loc1 Loc3 Loc4 Loc6 Writes)as[Signal LastHeap].
 assert(CompleteHeap:heap final=AguaLErecCiWrites.ciMemory(allocated(heap second)pointer(W 8))pointer index kind base amount).
 { rewrite Final;cbn[heap];rewrite LastHeap;unfold suffix;cbn[setLocs setLoc heap];rewrite ThirdHeap;reflexivity. }
 assert(RecordSmall:U pointer+8<wordModulus).
 { unfold PoolSmall in Small;rewrite PointerValue;lia. }
 refine(ex_intro _ lo(ex_intro _ amount(ex_intro _ base(ex_intro _ pointer(ex_intro _ (heap second) _))))).
 split;[symmetry;exact(front_id_ld64 _ _ _ _ Lo)|].
 split;[symmetry;exact(front_id_ld64 _ _ _ _ Amount)|].
 split;[exact Base|split;[rewrite Values,Signal;reflexivity|split;[exact CopiedHeap|split;[exact CompleteHeap|]]]].
 split;[exact PointerValue|split;[rewrite PointerValue;exact TotalRoom|split]].
 - rewrite Final;cbn[heap];rewrite LastHeap,AguaLErecCiFrame.other by discriminate.
   unfold suffix;cbn[setLocs setLoc heap];exact ThirdTop.
 - intros query Earlier;rewrite Final;cbn[heap];rewrite LastHeap,AguaLErecCiFrame.earlier.
   + unfold suffix;cbn[setLocs setLoc heap];apply Prefix;exact Earlier.
   + exact RecordSmall.
   + rewrite PointerValue;pose proof(U_range amount);lia.
Qed.
End AguaLErecCiMeaning.
Print Assumptions AguaLErecCiMeaning.loaded.
