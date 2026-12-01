(** Clearing the original memo makes every retained slot stale. The empty
    logical relation follows from the old bounded stamp invariant and the
    executed overflow guard, without assuming a fresh or zeroed array. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaSlots AguaL AguaLBceState AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLArenaMemoClearCode AguaLArenaMemoClearArithmetic AguaLArenaMemoClearFrame.
Import ListNotations X64Words AguaLArenaSlots AguaL AguaLBceState AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLArenaMemoClearCode AguaLArenaMemoClearArithmetic AguaLArenaMemoClearFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoClearEmpty.
Local Opaque U W add defaultCount.
Theorem memo_clear_empty K V schema codec VR m table:
 memoArray schema<>1%nat->MemoRelation K V schema codec VR m table->
 bound(memoControl schema)(words m(tier0 1))=true->
 add(readWord m(tier0 1)(memoControl schema))(W 2)<>W 0->
 MemoRelation K V schema codec VR(memoClearMemory schema m)(fun _=>None).
Proof.
 intros Other[Room[Nonzero[Region Meaning]]]Bound Guard.
 destruct(memo_clear_epoch(readWord m(tier0 1)(memoControl schema))Nonzero Guard)as[EpochBound[Old[New NewNonzero]]].
 assert(Stamp:memoStamp schema(memoClearMemory schema m)=add(memoStamp schema m)(W 1))by(apply memo_clear_stamp;exact Bound).
 assert(Growth:U(memoStamp schema(memoClearMemory schema m))=U(memoStamp schema m)+1).
 { rewrite Stamp;unfold memoStamp;rewrite New,Old;lia. }
 assert(NextNonzero:memoStamp schema(memoClearMemory schema m)<>W 0).
 { rewrite Stamp;exact NewNonzero. }
 destruct Region as[RegionBound[SlotBound[Outside HeaderBound]]].
 assert(Arrays:words(memoClearMemory schema m)(tier0(memoArray schema))=words m(tier0(memoArray schema))).
 { apply memo_clear_arrays;intro Same;apply(f_equal arr)in Same;cbn[arr tier0]in Same;congruence. }
 assert(Header:readWord(memoClearMemory schema m)(tier0(memoArray schema))(W 0)=readWord m(tier0(memoArray schema))(W 0)).
 { unfold readWord;rewrite Arrays;reflexivity. }
 assert(HeaderStale:eqb(readWord(memoClearMemory schema m)(tier0(memoArray schema))(W 0))(memoStamp schema(memoClearMemory schema m))=false).
 { apply eqb_false;intro Same;apply(f_equal U)in Same;rewrite Header,Growth in Same;lia. }
 assert(Base:memoBase schema(memoClearMemory schema m)=W 1)by(unfold memoBase;rewrite HeaderStale;reflexivity).
 assert(Count:memoCount schema(memoClearMemory schema m)=defaultCount(len64 m(tier0(memoArray schema)))).
 { unfold memoCount;rewrite HeaderStale;unfold len64;rewrite memo_clear_size;reflexivity. }
 assert(Slots:memoSlots schema(memoClearMemory schema m)=memoSlots schema m)by(apply memo_clear_slots;exact Other).
 assert(Stale:forall j,U j<memoSlots schema(memoClearMemory schema m)->
 memoSlotStamp schema(memoClearMemory schema m)j<>memoStamp schema(memoClearMemory schema m)).
 { intros j Inside Same;rewrite Slots in Inside;apply(f_equal U)in Same;rewrite memo_clear_slot_stamp,Growth in Same by exact Other;pose proof(SlotBound j Inside);lia. }
 assert(NewRegionBound:U(memoCount schema(memoClearMemory schema m))=0\/
 1<=U(memoBase schema(memoClearMemory schema m))/\U(memoBase schema(memoClearMemory schema m))+U(memoCount schema(memoClearMemory schema m))<=memoSlots schema(memoClearMemory schema m)).
 { rewrite Base,Count,Slots,one_unsigned;unfold memoSlots.
   destruct(default_count_bounds(len64 m(tier0(memoArray schema))))as[Zero|[Bounds Cap]];[left;exact Zero|right;split;lia]. }
 split;[rewrite memo_clear_size;exact Room|split;[exact NextNonzero|split]].
 - split;[exact NewRegionBound|split].
   + intros j Inside;rewrite Slots in Inside;rewrite memo_clear_slot_stamp,Growth by exact Other;pose proof(SlotBound j Inside);lia.
   + split;[intros j Beyond Inside;apply Stale;exact Inside|rewrite Header,Growth;lia].
 - assert(InBounds:forall j,InRegion(memoBase schema(memoClearMemory schema m))(memoCount schema(memoClearMemory schema m))j->
   U j<memoSlots schema(memoClearMemory schema m)).
   { intros j[Lower Upper];destruct NewRegionBound as[Zero|[Positive Capacity]];[rewrite Zero in Upper;lia|lia]. }
   unfold MemoAt;split.
   + intros j Inside Live;exfalso;exact(Stale j(InBounds j Inside)Live).
   + split.
     * intros j j' Inside Inside' Live;exfalso;exact(Stale j(InBounds j Inside)Live).
     * intros x value Impossible;discriminate.
Qed.
End AguaLArenaMemoClearEmpty.
Print Assumptions AguaLArenaMemoClearEmpty.memo_clear_empty.
