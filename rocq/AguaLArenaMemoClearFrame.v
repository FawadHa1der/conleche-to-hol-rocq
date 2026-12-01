(** The epoch reset changes exactly two control cells; all arrays, stored
    slot stamps, keys and payloads remain physically intact. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLHeapWrites AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaMemoLayout AguaLArenaMemoRecordGeometry AguaLArenaMemoClearCode.
Import ListNotations X64Words AguaL AguaLBceState AguaLHeapWrites AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaMemoLayout AguaLArenaMemoRecordGeometry AguaLArenaMemoClearCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoClearFrame.
Local Opaque U W add.
Lemma memo_clear_size schema m a:List.length(words(memoClearMemory schema m)a)=List.length(words m a).
Proof. unfold memoClearMemory;rewrite !size_set64;reflexivity. Qed.
Lemma memo_clear_arrays schema m a:a<>tier0 1->words(memoClearMemory schema m)a=words m a.
Proof. intro Other;unfold memoClearMemory;rewrite !words_set64_other by exact Other;reflexivity. Qed.
Lemma memo_clear_other_control schema m i:memoControl schema<>i->add(memoControl schema)(W 1)<>i->
 readWord(memoClearMemory schema m)(tier0 1)i=readWord m(tier0 1)i.
Proof. intros First Second;unfold memoClearMemory;rewrite !read_word_set64_index by assumption;reflexivity. Qed.
Lemma memo_clear_generation schema m:bound(memoControl schema)(words m(tier0 1))=true->
 readWord(memoClearMemory schema m)(tier0 1)(memoControl schema)=memoStamp schema m.
Proof.
 intro Bound;unfold memoClearMemory;rewrite read_word_set64_index by apply memo_control_successor_distinct.
 rewrite read_word_set64,tierEq_self,X64Words.eqb_refl,Bound;reflexivity.
Qed.
Lemma memo_clear_live schema m:bound(add(memoControl schema)(W 1))(words m(tier0 1))=true->
 readWord(memoClearMemory schema m)(tier0 1)(add(memoControl schema)(W 1))=W 0.
Proof.
 intro Bound;unfold memoClearMemory;rewrite read_word_set64,tierEq_self,X64Words.eqb_refl.
 assert(Next:bound(add(memoControl schema)(W 1))(words(set64 m(tier0 1)(memoControl schema)(add(readWord m(tier0 1)(memoControl schema))(W 1)))(tier0 1))=true).
 { unfold bound in *;rewrite size_set64;exact Bound. }
 rewrite Next;reflexivity.
Qed.
Lemma memo_clear_stamp schema m:bound(memoControl schema)(words m(tier0 1))=true->
 memoStamp schema(memoClearMemory schema m)=add(memoStamp schema m)(W 1).
Proof. intro Bound;unfold memoStamp at 1;rewrite memo_clear_generation by exact Bound;reflexivity. Qed.
Lemma memo_clear_slot_stamp schema m j:memoArray schema<>1%nat->
 memoSlotStamp schema(memoClearMemory schema m)j=memoSlotStamp schema m j.
Proof. intro Other;unfold memoSlotStamp,readWord;rewrite memo_clear_arrays;[reflexivity|intro Equal;apply(f_equal arr)in Equal;cbn[arr tier0]in Equal;congruence]. Qed.
Lemma memo_clear_slots schema m:memoArray schema<>1%nat->memoSlots schema(memoClearMemory schema m)=memoSlots schema m.
Proof. intro Other;unfold memoSlots,len64;rewrite memo_clear_size;reflexivity. Qed.
End AguaLArenaMemoClearFrame.
Print Assumptions AguaLArenaMemoClearFrame.memo_clear_stamp.
