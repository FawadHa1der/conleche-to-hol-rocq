(** Source-only draft. Compose the actual enclosing value-group invocation,
    initialized capacity and post-write readback. Live-record ownership is
    explicitly geometric and still must come from the installation context. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaLErecAlloc.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLErecInitializedPool.
From ConLeche Require Import AguaLErecVgCode.
From ConLeche Require Import AguaLErecVgEntry.
From ConLeche Require Import AguaLErecVgWrites.
From ConLeche Require Import AguaLErecVgReadback.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAbiLayout AguaLAbiInitialHeap
 AguaLErecAlloc AguaLErecAllocMeaning AguaLErecInitializedPool AguaLErecVgCode
 AguaLErecVgWrites AguaLErecVgReadback.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecVgMeaning.
Local Opaque U W add readWord set64.
Lemma frozen_other m base pointer kind array query :array<>tier0 136->
 readWord(frozenMemory m base pointer kind)array query=readWord m array query.
Proof.
 intro Other;unfold frozenMemory;cbn[fold_left].
 repeat rewrite read_word_set64_other by exact Other;reflexivity.
Qed.
Theorem loaded p initFuel initName initArgs table input pins mode modeValue initialLocals initValues
 fuel name allocName pointer kind s values final :
 abiTabOk table=true ->
 invoke p(exec p initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s)->
 lookup p name=Some(vgFunction allocName)->lookup p allocName=Some allocFunction ->
 U pointer+8<=U(readWord(heap s)(tier0 1)(W 129))->
 invoke p(exec p fuel)name[pointer;kind]s=Ok(values,final)->
 exists base,
 base=readWord(heap s)(tier0 1)(W 129)/\values=[base]/\
 U base+6<=Z.of_nat(List.length(words(heap s)(tier0 136)))/\
 heap final=frozenMemory(allocated(heap s)base(W 6))base pointer kind/\
 U(readWord(heap final)(tier0 1)(W 129))=U base+6/\
 PreservesBelow(heap s)(heap final)base.
Proof.
 intros Checked Initialized Lookup AllocLookup Owned Run.
 pose proof(loaded_call_pool table input pins mode modeValue p initFuel initName initArgs
  initialLocals initValues s Checked Initialized)as Small.
 destruct(AguaLErecVgEntry.loaded p initFuel initName initArgs table input pins mode modeValue initialLocals initValues
  fuel name allocName pointer kind s values final Checked Initialized Lookup AllocLookup Run)
  as(k & base & allocatedState & signal & last & Fuel & Allocation & Locals & Writes & Values & Final).
 destruct Allocation as(Base & Allocated & Room & Top & Pool & Frame & Bytes & Globals).
 change(U(W 6))with 6 in Room,Top.
 assert(NoWrap:U base+6<wordModulus)by(unfold PoolSmall in Small;lia).
 assert(Old:U pointer+8<=U base)by(rewrite Base;exact Owned).
 set(suffix:=setLocs allocatedState[2%nat][base]).
 assert(Loc0:locals suffix 0%nat=pointer)by(unfold suffix;cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite Locals;reflexivity).
 assert(Loc1:locals suffix 1%nat=kind)by(unfold suffix;cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite Locals;reflexivity).
 assert(Loc2:locals suffix 2%nat=base)by reflexivity.
 assert(SmallSuffix:U(locals suffix 2%nat)+6<wordModulus)by(rewrite Loc2;exact NoWrap).
 assert(OwnedSuffix:U(locals suffix 0%nat)+8<=U(locals suffix 2%nat))by(rewrite Loc0,Loc2;exact Old).
 destruct(AguaLErecVgReadback.execution p(exec p k)suffix signal last Writes SmallSuffix OwnedSuffix)
  as(Signal & LastHeap & Prefix).
 rewrite Loc0,Loc1,Loc2 in LastHeap;rewrite Loc2 in Signal,Prefix.
 assert(Heap:heap final=frozenMemory(allocated(heap s)base(W 6))base pointer kind).
 { rewrite Final;cbn[heap];rewrite LastHeap;unfold suffix;cbn[setLocs setLoc heap];rewrite Allocated;reflexivity. }
 exists base;split;[exact Base|split;[rewrite Values,Signal;reflexivity|split;[exact Room|split;[exact Heap|split]]]].
 - rewrite Final;cbn[heap];rewrite LastHeap,frozen_other by discriminate.
   unfold suffix;cbn[setLocs setLoc heap];exact Top.
 - intros query Earlier;rewrite Final;cbn[heap];rewrite(Prefix query Earlier).
   unfold suffix;cbn[setLocs setLoc heap];apply Frame;left;discriminate.
Qed.
End AguaLErecVgMeaning.
Print Assumptions AguaLErecVgMeaning.loaded.
