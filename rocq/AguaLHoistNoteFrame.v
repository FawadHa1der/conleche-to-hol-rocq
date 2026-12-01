(** Dependency notes only write the hoist workspace; all source stores,
    name/seen memo relations, allocation frontiers and input bytes survive. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLBceState AguaLArenaWriteRecord
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistNote.
Import X64Words AguaL AguaLArenaMemory AguaLBceState AguaLArenaWriteRecord
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistNote.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistNoteFrame.
Theorem memo_store schema m address value table:
 memoArray schema<>200%nat->HoistSparseRelation schema m table->
 HoistSparseRelation schema(set64 m(tier0 200)address value)table.
Proof.
 intros Other Before;eapply(memo_frame_relation word word schema hoistWordCodec HoistWordValue m).
 - split.
   + apply words_set64_other;intro Same;apply(f_equal arr)in Same;cbn[arr tier0]in Same;congruence.
   + split;[unfold readWord;rewrite words_set64_other by discriminate;reflexivity|apply size_set64].
 - intros w v Value;exact Value.
 - exact Before.
Qed.
Theorem sparse schema m index current target stack count found table:
 memoArray schema<>200%nat->HoistSparseRelation schema m table->
 HoistSparseRelation schema(noteMemory m index current target stack count found)table.
Proof. intros Other Before;unfold noteMemory;destruct(noteGuard m index current target found);[repeat apply memo_store;assumption|exact Before]. Qed.
Theorem frame m index current target stack count found:
 HoistFrame m(noteMemory m index current target stack count found).
Proof.
 unfold noteMemory;destruct(noteGuard m index current target found);[|apply AguaLHoistFrame.refl].
 eapply AguaLHoistFrame.trans;apply AguaLHoistFrame.array_write;lia.
Qed.
Theorem frontier m index current target stack count found address:
 readWord(noteMemory m index current target stack count found)(tier0 1)address=readWord m(tier0 1)address.
Proof.
 unfold noteMemory;destruct(noteGuard m index current target found);[|reflexivity].
 unfold readWord;repeat rewrite words_set64_other by discriminate;reflexivity.
Qed.
End AguaLHoistNoteFrame.
Print Assumptions AguaLHoistNoteFrame.sparse.
Print Assumptions AguaLHoistNoteFrame.frame.
