(** Original nested-list member routing derives its child invocation and both
    checked field writes. The child call is a conclusion, never an oracle. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLRestoreStep AguaLFrontDeclMemberNatural
 AguaLFrontInductiveSlotCode AguaLFrontInductiveSlotExecution AguaLFrontInductiveMemberCode
 AguaLFrontInductiveMemberReframe AguaLFrontInductiveNumExecution AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveNListIdsMemory.
Import ListNotations X64Words AguaL AguaLRestoreStep AguaLFrontDeclMemberNatural
 AguaLFrontInductiveSlotCode AguaLFrontInductiveSlotExecution AguaLFrontInductiveMemberCode
 AguaLFrontInductiveMemberReframe AguaLFrontInductiveNumExecution AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveNListIdsMemory.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMemberNestedExecution.
Local Opaque word byte U W eqb invoke exec bound add set64.
Theorem ind_member_nested_execution p fuel name s kind base position key start offset element returned final:
 lookup p name=Some exactIndMember->lookup p "ind_slot"=Some exactIndSlot->
 indSlotValues kind key=[W 7;offset;element]->lookup p "fld_put"=Some exactIndFieldPut->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[kind;base;position;key;start]s=Ok(returned,final)->
 U position<U start/\locals final=locals s/\exists values after,
 invoke p(exec p(Datatypes.S fuel))"ind_list"[start;element]s=Ok(values,after)/\
 returned=[hd(W 0)(tl(tl values))]/\
 heap final=indNListIdsMemory(heap after)kind base offset(hd(W 0)values)(hd(W 0)(tl values))/\
 bound(add base offset)(words(heap after)(indFieldArray kind))=true/\
 bound(add base(add offset(W 1)))(words(indFieldMemory(heap after)kind base offset(hd(W 0)values))(indFieldArray kind))=true.
Proof.
 intros Code Slot Meaning Put Run;unfold invoke at 1 in Run;rewrite Code in Run.
 change(restoreStep p(exec p(Datatypes.S fuel))indMemberBody s(localsInit[kind;base;position;key;start])=Ok(returned,final))in Run.
 unfold indMemberBody in Run.
 rewrite(restore_call p(exec p(Datatypes.S fuel))[5%nat;6%nat;7%nat]"ind_slot"[Var 0;Var 3]
 indMemberTail s(localsInit[kind;base;position;key;start])[kind;key])in Run by reflexivity.
 rewrite(ind_slot_invoke p fuel "ind_slot" s kind key Slot),Meaning in Run;cbn[bind]in Run.
 unfold restoreStep,indMemberTail in Run;cbn[assignLocals]in Run.
 do 6 normalize_constants Run.
 destruct(U start<=?U position)eqn:Progress;normalize_constants Run;[discriminate|].
 apply Z.leb_gt in Progress.
 match type of Run with context[invoke ?program ?interpreter "ind_list" ?args(State(heap ?caller)?ls)]=>
 rewrite(member_invoke_reframe program interpreter "ind_list" args caller ls)in Run end.
 destruct(invoke p(exec p(Datatypes.S fuel))"ind_list"[start;element]s)as[[values after]|error]eqn:Call;
 normalize_constants Run;[|discriminate].
 ind_field_write Run Put fuel;ind_field_write Run Put fuel.
 normalize_constants Run;normalize_constants Run.
 injection Run as Returned Final;subst returned final.
 split;[exact Progress|split;[reflexivity|exists values,after]].
 split;[reflexivity|split;[reflexivity|split;[reflexivity|split;assumption]]].
Qed.
End AguaLFrontInductiveMemberNestedExecution.
Print Assumptions AguaLFrontInductiveMemberNestedExecution.ind_member_nested_execution.
