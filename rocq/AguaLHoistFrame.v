(** Hoisting may write its own memo arrays75/76, workspace200 and control
    slots73 upward. All constructor data, frontend IDs and declarations
    lie below those boundaries and retain their full source meanings. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceFacts AguaLBceState AguaLArenaWriteRecord AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaMemoLayout AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelState AguaLArenaLevelPhysical
 AguaLFrontTableFrame AguaLFrontNonExprFrame.
Import ListNotations X64Words AguaL AguaLBceFacts AguaLBceState AguaLArenaWriteRecord AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaMemoLayout AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelState AguaLArenaLevelPhysical
 AguaLFrontTableFrame AguaLFrontNonExprFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistFrame.
Record HoistFrame m final:Prop:={
 hoist_frame_arrays:forall a,(arr a<75)%nat->a<>tier0 1->words final a=words m a;
 hoist_frame_sizes:forall a,List.length(words final a)=List.length(words m a);
 hoist_frame_low:forall i,U i<73->readWord final(tier0 1)i=readWord m(tier0 1)i;
 hoist_frame_bytes:forall a,bytes final a=bytes m a
}.
Theorem refl m:HoistFrame m m.
Proof. constructor;intros;reflexivity. Qed.
Theorem trans m middle final:HoistFrame m middle->HoistFrame middle final->HoistFrame m final.
Proof.
 intros First Last;constructor.
 - intros a Low Other;rewrite(hoist_frame_arrays _ _ Last a Low Other);exact(hoist_frame_arrays _ _ First a Low Other).
 - intro a;rewrite(hoist_frame_sizes _ _ Last a);exact(hoist_frame_sizes _ _ First a).
 - intros i Low;rewrite(hoist_frame_low _ _ Last i Low);exact(hoist_frame_low _ _ First i Low).
 - intro a;rewrite(hoist_frame_bytes _ _ Last a);exact(hoist_frame_bytes _ _ First a).
Qed.
Theorem array_write m array index value:(75<=array)%nat->HoistFrame m(set64 m(tier0 array)index value).
Proof.
 intro High;constructor.
 - intros a Low Other;apply words_set64_other;intro Same;apply(f_equal arr)in Same;cbn[arr tier0]in Same;lia.
 - intro a;apply size_set64.
 - intros i Low;unfold readWord;rewrite words_set64_other;[reflexivity|intro Same;apply(f_equal arr)in Same;cbn[arr tier0]in Same;lia].
 - intro a;reflexivity.
Qed.
Theorem control_write m index value:73<=U index->HoistFrame m(set64 m(tier0 1)index value).
Proof.
 intro High;constructor.
 - intros a Low Other;apply words_set64_other;congruence.
 - intro a;apply size_set64.
 - intros i Low;apply read_word_set64_index;intro Same;subst index;lia.
 - intro a;reflexivity.
Qed.
Theorem store c m final:HoistFrame m final->StoreReadFrame(constructorSchema c)m final.
Proof.
 intro Frame;constructor.
 - apply(hoist_frame_sizes _ _ Frame).
 - apply(hoist_frame_low _ _ Frame);vm_compute;reflexivity.
 - apply(hoist_frame_low _ _ Frame);vm_compute;reflexivity.
 - intros t Tier;destruct(tier_word_cases t Tier)as[->| ->];unfold count;
   destruct c;apply(hoist_frame_low _ _ Frame);vm_compute;reflexivity.
 - intro t;split;apply(hoist_frame_arrays _ _ Frame).
   all:try(destruct c;cbn[arr tierA constructorSchema recordArray slotArray];lia).
   all:intro Same;apply(f_equal arr)in Same;destruct c;discriminate.
Qed.
Theorem table array counter sparse stamp m final:
 (array<75)%nat->array<>1%nat->(sparse<75)%nat->sparse<>1%nat->U counter<73->U stamp<73->HoistFrame m final->
 FrontTableFrame array counter(MemoSchema sparse stamp)m final.
Proof.
 intros DenseBound Dense SparseBound Sparse Counter Stamp Frame;constructor.
 - apply(hoist_frame_arrays _ _ Frame);[exact DenseBound|intro Same;apply(f_equal arr)in Same;exact(Dense Same)].
 - exact(hoist_frame_low _ _ Frame counter Counter).
 - split;[apply(hoist_frame_arrays _ _ Frame);[exact SparseBound|intro Same;apply(f_equal arr)in Same;exact(Sparse Same)]|split].
   + exact(hoist_frame_low _ _ Frame stamp Stamp).
   + apply(hoist_frame_sizes _ _ Frame).
Qed.
Theorem nonexpr m final:HoistFrame m final->NonExprFrame m final.
Proof.
 intro Frame;constructor.
 - intros c _;apply store;exact Frame.
 - intros a Which;apply(hoist_frame_arrays _ _ Frame).
   + destruct Which as[H|[H|[H|[H|H]]]];rewrite H;cbn[arr tier0];lia.
   + intro Same;apply(f_equal arr)in Same;destruct Which as[H|[H|[H|[H|H]]]];rewrite H in Same;discriminate.
 - unfold poolTop;apply(hoist_frame_low _ _ Frame);vm_compute;reflexivity.
 - apply table;try exact Frame;try discriminate;try lia;vm_compute;reflexivity.
Qed.
Theorem shared names levels m final:HoistFrame m final->NameLevelState names levels m->NameLevelState names levels final.
Proof.
 intros Frame State;eapply(name_level_state_read_frame names levels m final).
 - intro c;apply store;exact Frame.
 - apply(hoist_frame_arrays _ _ Frame);[cbn[arr tier0];lia|discriminate].
 - apply(hoist_frame_arrays _ _ Frame);[cbn[arr tier0];lia|discriminate].
 - intro t;apply(hoist_frame_arrays _ _ Frame);[cbn[arr tierA];lia|intro Same;apply(f_equal arr)in Same;discriminate].
 - intro t;apply(hoist_frame_arrays _ _ Frame);[cbn[arr tierA];lia|intro Same;apply(f_equal arr)in Same;discriminate].
 - intro t;apply(hoist_frame_arrays _ _ Frame);[cbn[arr tierA];lia|intro Same;apply(f_equal arr)in Same;discriminate].
 - exact State.
Qed.
End AguaLHoistFrame.
Print Assumptions AguaLHoistFrame.shared.
