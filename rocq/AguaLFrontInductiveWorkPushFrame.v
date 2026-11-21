(** The final append store cannot overwrite its count header or any earlier
    allocated list word. Its checked write yields exact new-word readback. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLWordStoreFrame AguaLFrontInductiveWorkCode.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLWordStoreFrame AguaLFrontInductiveWorkCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveWorkPushFrame.
Local Opaque U W add sub.
Theorem work_push_write m array base value oldtop:
 WorkReady m array->U base=U oldtop+1->bound base(words m(tier0 array))=true->
 WorkReady(set64 m(tier0 array)base value)array/\
 readWord(set64 m(tier0 array)base value)(tier0 array)(W 0)=readWord m(tier0 array)(W 0)/\
 readWord(set64 m(tier0 array)base value)(tier0 array)base=value/\
 WordStoreFrame[array]m(set64 m(tier0 array)base value)/\
 WorkPrefix m(set64 m(tier0 array)base value)array oldtop.
Proof.
 intros[Small Ready]Base Bound.
 assert(Header:readWord(set64 m(tier0 array)base value)(tier0 array)(W 0)=readWord m(tier0 array)(W 0)).
 { apply read_word_set64_index;intro Same;apply(f_equal U)in Same;change(U(W 0))with 0 in Same;pose proof(U_range oldtop);lia. }
 split;[split|split;[exact Header|split;[apply read_word_here;exact Bound|split]]].
 - unfold WorkSmall in *;rewrite size_set64;exact Small.
 - rewrite Header,size_set64;exact Ready.
 - apply word_store_write;left;reflexivity.
 - intros i Inside;apply read_word_set64_index;intro Same;apply(f_equal U)in Same;lia.
Qed.
End AguaLFrontInductiveWorkPushFrame.
Print Assumptions AguaLFrontInductiveWorkPushFrame.work_push_write.
