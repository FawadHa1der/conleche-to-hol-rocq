(** Every successful original nested member call derives its actual child
    invocation, sufficient fuel and exact physical pointer/count publication. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberDepth
 AguaLFrontInductiveMemberNestedKind AguaLFrontInductiveMemberNestedExecution AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveNListIdsReadback AguaLFrontInductiveFieldStoreFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberDepth
 AguaLFrontInductiveMemberNestedKind AguaLFrontInductiveMemberNestedExecution AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveNListIdsReadback AguaLFrontInductiveFieldStoreFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMemberNestedCall.
Theorem ind_member_nested_call p fuel name s kind base position key start offset element returned final:
 lookup p name=Some exactIndMember->lookup p "ind_slot"=Some exactIndSlot->
 indSlotValues kind key=[W 7;offset;element]->lookup p "fld_put"=Some exactIndFieldPut->
 invoke p(exec p fuel)name[kind;base;position;key;start]s=Ok(returned,final)->
 U position<U start/\locals final=locals s/\exists remaining values after,
 fuel=Datatypes.S(Datatypes.S remaining)/\
 invoke p(exec p(Datatypes.S remaining))"ind_list"[start;element]s=Ok(values,after)/\
 returned=[hd(W 0)(tl(tl values))]/\
 heap final=indNListIdsMemory(heap after)kind base offset(hd(W 0)values)(hd(W 0)(tl values))/\
 readWord(heap final)(indFieldArray kind)(add base offset)=hd(W 0)values/\
 readWord(heap final)(indFieldArray kind)(add base(add offset(W 1)))=hd(W 0)(tl values)/\
 WordStoreFrame[70]%nat(heap after)(heap final).
Proof.
 intros Code Slot Meaning Put Run;destruct fuel as[|fuel].
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - destruct fuel as[|fuel].
   + exfalso;eapply invoke_one_call_rejected;[exact Code|exact Run].
   + destruct(ind_member_nested_execution p fuel name s kind base position key start offset element returned final Code Slot Meaning Put Run)
     as[Progress[Locals[values[after[Call[Returned[Heap[Pointer Count]]]]]]]].
     destruct(ind_nlist_ids_fields_readback(heap after)kind base offset(hd(W 0)values)(hd(W 0)(tl values))Pointer Count)
     as[PointerRead CountRead].
     split;[exact Progress|split;[exact Locals|exists fuel,values,after]].
     split;[reflexivity|split;[exact Call|split;[exact Returned|split;[exact Heap|]]]].
     rewrite Heap;split;[exact PointerRead|split;[exact CountRead|]].
     apply ind_nlist_ids_fields_frame;exact(ind_slot_nested_nonrule kind key offset element Meaning).
Qed.
End AguaLFrontInductiveMemberNestedCall.
Print Assumptions AguaLFrontInductiveMemberNestedCall.ind_member_nested_call.
