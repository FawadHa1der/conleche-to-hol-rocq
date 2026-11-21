(** The original nested member and complete object-list control compose:
    actual pointer/count/endpoint results and non-wrapping counts are derived. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveMemberNestedCall
 AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListEntry.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveMemberNestedCall
 AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListEntry.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMemberNestedResult.
Theorem ind_member_nested_result p fuel name s kind base position key start offset element returned final:
 lookup p name=Some exactIndMember->lookup p "ind_slot"=Some exactIndSlot->
 indSlotValues kind key=[W 7;offset;element]->lookup p "fld_put"=Some exactIndFieldPut->
 lookup p "ind_list"=Some exactIndObjectList->
 invoke p(exec p fuel)name[kind;base;position;key;start]s=Ok(returned,final)->
 U position<U start/\locals final=locals s/\exists remaining vector count ending objects after,
 fuel=Datatypes.S(Datatypes.S remaining)/\
 invoke p(exec p(Datatypes.S remaining))"ind_list"[start;element]s=Ok([vector;count;ending],after)/\
 returned=[ending]/\U count=Z.of_nat objects/\Z.of_nat objects<wordModulus/\
 heap final=indNListIdsMemory(heap after)kind base offset vector count/\
 readWord(heap final)(indFieldArray kind)(add base offset)=vector/\
 readWord(heap final)(indFieldArray kind)(add base(add offset(W 1)))=count/\
 WordStoreFrame[70]%nat(heap after)(heap final).
Proof.
 intros Code Slot Meaning Put List Run.
 destruct(ind_member_nested_call p fuel name s kind base position key start offset element returned final
 Code Slot Meaning Put Run)as[Progress[Locals[remaining[values[after[Fuel[Call[Returned[Heap[Pointer[CountRead Frame]]]]]]]]]]].
 destruct(ind_object_list_result p(Datatypes.S remaining)"ind_list" s start element values after List Call)
 as[AfterLocals[vector[count[ending[objects[Values[CountModel[CountBound ObjectBound]]]]]]]].
 subst values;cbn[hd tl]in Call,Returned,Heap,Pointer,CountRead.
 split;[exact Progress|split;[exact Locals|exists remaining,vector,count,ending,objects,after]].
 split;[exact Fuel|split;[exact Call|split;[exact Returned|split;[exact CountBound|split;[exact ObjectBound|]]]]].
 split;[exact Heap|split;[exact Pointer|split;assumption]].
Qed.
End AguaLFrontInductiveMemberNestedResult.
Print Assumptions AguaLFrontInductiveMemberNestedResult.ind_member_nested_result.
