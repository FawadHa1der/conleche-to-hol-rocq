(** The actual workspace allocator derives its fresh interval and exact
    growth while preserving all prior allocated words and unrelated state. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontIdGet AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkExecution AguaLFrontInductiveWorkGeometry AguaLFrontInductiveWorkFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontIdGet AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkExecution AguaLFrontInductiveWorkGeometry AguaLFrontInductiveWorkFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveWorkReady.
Local Opaque U W add sub.
Theorem work_alloc_ready_execution p fuel name array s size returned final:
 lookup p name=Some(exactWorkAlloc array)->WorkReady(heap s)array->
 invoke p(exec p fuel)name[size]s=Ok(returned,final)->
 locals final=locals s/\exists base,returned=[base]/\
 U base=U(readWord(heap s)(tier0 array)(W 0))+1/\
 U(readWord(heap final)(tier0 array)(W 0))=U(readWord(heap s)(tier0 array)(W 0))+U size/\
 WorkReady(heap final)array/\WordStoreFrame[array](heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)array(readWord(heap s)(tier0 array)(W 0)).
Proof.
 intros Lookup Ready Run.
 destruct(work_alloc_success p fuel name array s size returned final Lookup Run)
 as(Locals & top & Returned & Load & Nonempty & BaseRoom & SizeRoom & Bound & Heap).
 pose proof(front_id_ld64(heap s)(tier0 array)(W 0)top Load)as Header.
 destruct(work_alloc_geometry(heap s)array top size Ready Header BaseRoom SizeRoom)as[Base[Top Capacity]].
 destruct(work_alloc_ready(heap s)array top size Ready Header BaseRoom SizeRoom Bound)as[After Count].
 split;[exact Locals|exists(workAllocBase top);split;[exact Returned|]].
 rewrite Header,Heap;split;[exact Base|split;[exact Count|split;[exact After|apply work_alloc_frame]]].
Qed.
End AguaLFrontInductiveWorkReady.
Print Assumptions AguaLFrontInductiveWorkReady.work_alloc_ready_execution.
