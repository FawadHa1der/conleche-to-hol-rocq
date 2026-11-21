(** The allocator touches only the parameter arena's header. All old
    parameter payloads and physical declaration rows are retained. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamArrayFrame
 AguaLFrontInductiveAllocCode AguaLFrontInductiveAllocGeometry.
Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamArrayFrame
 AguaLFrontInductiveAllocCode AguaLFrontInductiveAllocGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveAllocFrame.
Local Opaque U W add sub.
Theorem inductive_alloc_frame m top size:
 ParamWriteFrame m(inductiveAllocMemory m top size)/\ParamArrayFrame m(inductiveAllocMemory m top size)/\
 ParamPrefix m(inductiveAllocMemory m top size)top.
Proof.
 split;[apply param_frame_write|split;[apply param_array_write|intros i Inside]].
 unfold inductiveAllocMemory;apply read_word_set64_index;intro Same;apply(f_equal U)in Same;change(U(W 0))with 0 in Same;lia.
Qed.
Theorem inductive_alloc_ready m top size:
 ParamReady m->readWord m(tier0 68)(W 0)=top->
 U(inductiveAllocBase top)<=U(len64 m(tier0 68))->
 U size<=U(sub(len64 m(tier0 68))(inductiveAllocBase top))->
 bound(W 0)(words m(tier0 68))=true->
 ParamReady(inductiveAllocMemory m top size)/\
 U(readWord(inductiveAllocMemory m top size)(tier0 68)(W 0))=U top+U size.
Proof.
 intros Ready Header BaseRoom SizeRoom Bound.
 destruct(inductive_alloc_geometry m top size Ready Header BaseRoom SizeRoom)as[Base[Top Capacity]].
 assert(After:readWord(inductiveAllocMemory m top size)(tier0 68)(W 0)=inductiveAllocTop top size).
 { unfold inductiveAllocMemory;apply read_word_here;exact Bound. }
 assert(Count:U(readWord(inductiveAllocMemory m top size)(tier0 68)(W 0))=U top+U size)by now rewrite After,Top.
 split;[split|exact Count].
 - eapply param_small_frame;[apply(inductive_alloc_frame m top size)|exact(proj1 Ready)].
 - rewrite Count;unfold inductiveAllocMemory;rewrite size_set64;exact Capacity.
Qed.
End AguaLFrontInductiveAllocFrame.
Print Assumptions AguaLFrontInductiveAllocFrame.inductive_alloc_ready.
