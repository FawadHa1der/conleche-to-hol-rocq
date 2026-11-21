(** Workspace allocation changes only its physical count header. Earlier
    record/list words remain readable and the exact ready invariant survives. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLWordStoreFrame AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkGeometry.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLWordStoreFrame AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveWorkFrame.
Local Opaque U W add sub.
Theorem work_alloc_frame m array top size:
 WordStoreFrame[array]m(workAllocMemory m array top size)/\WorkPrefix m(workAllocMemory m array top size)array top.
Proof.
 split;[apply word_store_write;left;reflexivity|intros i Inside].
 unfold workAllocMemory;apply read_word_set64_index;intro Same;apply(f_equal U)in Same;change(U(W 0))with 0 in Same;lia.
Qed.
Theorem work_ready_array m final array:words final(tier0 array)=words m(tier0 array)->WorkReady m array->WorkReady final array.
Proof. intros Array Ready;unfold WorkReady,WorkSmall,readWord in *;rewrite Array;exact Ready. Qed.
Theorem work_alloc_ready m array top size:
 WorkReady m array->readWord m(tier0 array)(W 0)=top->
 U(workAllocBase top)<=U(len64 m(tier0 array))->
 U size<=U(sub(len64 m(tier0 array))(workAllocBase top))->
 bound(W 0)(words m(tier0 array))=true->
 WorkReady(workAllocMemory m array top size)array/\
 U(readWord(workAllocMemory m array top size)(tier0 array)(W 0))=U top+U size.
Proof.
 intros Ready Header BaseRoom SizeRoom Bound.
 destruct(work_alloc_geometry m array top size Ready Header BaseRoom SizeRoom)as[Base[Top Capacity]].
 assert(After:readWord(workAllocMemory m array top size)(tier0 array)(W 0)=workAllocTop top size).
 { unfold workAllocMemory;apply read_word_here;exact Bound. }
 assert(Count:U(readWord(workAllocMemory m array top size)(tier0 array)(W 0))=U top+U size)by now rewrite After,Top.
 split;[split|exact Count].
 - unfold WorkSmall,workAllocMemory;rewrite size_set64;exact(proj1 Ready).
 - rewrite Count;unfold workAllocMemory;rewrite size_set64;exact Capacity.
Qed.
End AguaLFrontInductiveWorkFrame.
Print Assumptions AguaLFrontInductiveWorkFrame.work_alloc_ready.
