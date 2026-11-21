(** Compose actual source execution and guard arithmetic into the arena
    invariant required by every subsequent declaration and inductive member. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamArrayFrame
 AguaLFrontInductiveAllocCode AguaLFrontInductiveAllocExecution AguaLFrontInductiveAllocGeometry AguaLFrontInductiveAllocFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamArrayFrame
 AguaLFrontInductiveAllocCode AguaLFrontInductiveAllocExecution AguaLFrontInductiveAllocGeometry AguaLFrontInductiveAllocFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveAllocReady.
Local Opaque U W add sub.
Theorem inductive_alloc_ready_execution p fuel name s size returned final:
 lookup p name=Some exactInductiveAlloc->ParamReady(heap s)->
 invoke p(exec p fuel)name[size]s=Ok(returned,final)->
 locals final=locals s /\exists base,returned=[base] /\
 U base=U(readWord(heap s)(tier0 68)(W 0))+1 /\
 U(readWord(heap final)(tier0 68)(W 0))=U(readWord(heap s)(tier0 68)(W 0))+U size /\
 ParamReady(heap final)/\ParamWriteFrame(heap s)(heap final)/\ParamArrayFrame(heap s)(heap final)/\
 ParamPrefix(heap s)(heap final)(readWord(heap s)(tier0 68)(W 0)).
Proof.
 intros Lookup Ready Run.
 destruct(inductive_alloc_success p fuel name s size returned final Lookup Run)
 as(Locals & top & Returned & Load & Nonempty & BaseRoom & SizeRoom & Bound & Heap).
 pose proof(front_id_ld64(heap s)(tier0 68)(W 0)top Load)as Header.
 destruct(inductive_alloc_geometry(heap s)top size Ready Header BaseRoom SizeRoom)as[Base[Top Capacity]].
 destruct(inductive_alloc_ready(heap s)top size Ready Header BaseRoom SizeRoom Bound)as[After Count].
 split;[exact Locals|exists(inductiveAllocBase top);split;[exact Returned|]].
 rewrite Header,Heap;split;[exact Base|split;[exact Count|split;[exact After|apply inductive_alloc_frame]]].
Qed.
End AguaLFrontInductiveAllocReady.
Print Assumptions AguaLFrontInductiveAllocReady.inductive_alloc_ready_execution.
