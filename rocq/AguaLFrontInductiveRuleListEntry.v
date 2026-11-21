(** Original ind_list in rule mode derives contiguous physical allocation:
    its returned base follows the old header, the count is exact, and the
    final header grows by three times the number of actual rule objects. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted
 AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveFieldAllocExecution
 AguaLFrontInductiveSizeCode AguaLFrontInductiveSizeExecution AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups
 AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListTrace AguaLFrontInductiveObjectListCount AguaLFrontInductiveObjectListEntry
 AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleListTrace.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted
 AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveFieldAllocExecution
 AguaLFrontInductiveSizeCode AguaLFrontInductiveSizeExecution AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups
 AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListTrace AguaLFrontInductiveObjectListCount AguaLFrontInductiveObjectListEntry
 AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleListTrace.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleListEntry.
Local Opaque U W add.
Theorem ind_rule_list_result p calls fuel name s start returned final:
 lookup p name=Some exactIndObjectList->lookup p "ind_size"=Some exactIndSize->
 lookup p "fld_alloc"=Some(exactIndFieldAlloc "ifr_alloc" "ifl_alloc")->
 lookup p "ifr_alloc"=Some(exactWorkAlloc 70)->lookup p "ifl_alloc"=Some(exactWorkAlloc 71)->
 lookup p "ind_obj"=Some exactIndObject->IndObjectLexicalLookups p->IndRuleLookups p->
 WordStoreClosed[70;71]%nat calls p->calls "ind_member"=true->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkReady(heap s)71->
 invoke p(exec p fuel)name[start;W 3]s=Ok(returned,final)->
 WorkReady(heap final)71/\WordStoreFrame[71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0))/\
 exists base count ending objects,returned=[base;count;ending]/\
 U base=U(readWord(heap s)(tier0 71)(W 0))+1/\U count=Z.of_nat objects/\
 U(readWord(heap final)(tier0 71)(W 0))=U(readWord(heap s)(tier0 71)(W 0))+3*Z.of_nat objects.
Proof.
 intros Code SizeCode AllocateCode Records Lists ObjectCode Lexical Fields Safe Member Size Ready Run.
 apply invoke_body with(fd:=exactIndObjectList)in Run;[|exact Code].
 destruct Run as[signal[last[Body[Returned Final]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)indObjectListBody(State(heap s)(localsInit[start;W 3]))=Ok(signal,last))in Body.
 destruct(ind_object_list_body p fuel(State(heap s)(localsInit[start;W 3]))signal last Body)
 as[Bound[b[sizeValues[sized[allocationValues[allocated[objects[count[ending[Byte[Open[SizeCall[Allocate[Trace[Signal Count]]]]]]]]]]]]]]].
 change(locals(State(heap s)(localsInit[start;W 3]))1)with(W 3)in SizeCall,Allocate.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ SizeCall)|].
 rewrite(ind_size_invoke p fuel "ind_size"(State(heap s)(localsInit[start;W 3]))(W 3)SizeCode)in SizeCall.
 injection SizeCall as <- <-;change(indSizeValue(W 3))with(W 3)in Allocate;cbn[hd]in Allocate.
 destruct(ind_field_alloc_execution p fuel "fld_alloc" "ifr_alloc" "ifl_alloc"
 (setLoc(State(heap s)(localsInit[start;W 3]))8(W 3))(W 3)(W 0)allocationValues allocated
 AllocateCode Records Lists Ready Allocate)
 as(AllocatedLocals & base & Values & Fresh & Header & AllocatedReady & Block & AllocatedFrame & Prefix).
 change(indFieldAllocArray(W 3))with 71%nat in *;change(U(W 0))with 0 in Header.
 cbn[setLoc heap]in Header,Fresh,AllocatedFrame,Prefix;rewrite Z.add_0_r in Header.
 subst allocationValues;cbn[hd]in Trace,Signal.
 set(ready:=setLoc(setLoc allocated 3 base)2(add start(W 1))).
 change(IndObjectListTrace p ready objects signal last)in Trace.
 assert(ReadyHeap:heap ready=heap allocated)by reflexivity.
 assert(ReadyKind:locals ready 1=W 3).
 { unfold ready;cbn[locals setLoc Nat.eqb];rewrite AllocatedLocals;reflexivity. }
 assert(ReadyWidth:locals ready 8=W 3).
 { unfold ready;cbn[locals setLoc Nat.eqb];rewrite AllocatedLocals;reflexivity. }
 assert(ReadyZero:locals ready 4=W 0).
 { unfold ready;cbn[locals setLoc Nat.eqb];rewrite AllocatedLocals;reflexivity. }
 assert(ReadySize:Z.of_nat(List.length(AguaL.bytes(heap ready)243))<wordModulus).
 { rewrite ReadyHeap,(word_store_bytes _ _ _ AllocatedFrame);exact Size. }
 destruct(ind_rule_list_trace p calls ready objects signal last AllocateCode Records Lists ObjectCode Lexical Fields Safe Member
 Trace ReadySize AllocatedReady ReadyKind ReadyWidth)as[LastReady[LastHeader[LastFrame LastPrefix]]].
 rewrite ReadyHeap in LastHeader,LastFrame,LastPrefix.
 pose proof(ind_object_trace_counter p ready objects signal last Trace ReadyZero)as Counter.
 subst signal final;cbn[retVal]in Returned.
 split;[exact LastReady|split;[eapply word_store_trans;[exact AllocatedFrame|exact LastFrame]|split]].
 - intros index Index;rewrite LastPrefix;[apply Prefix;exact Index|rewrite Header;exact Index].
 - exists base,count,ending,objects;split;[exact Returned|split;[exact Fresh|split]].
   + destruct Counter as[otherCount[otherEnding[Same[Number Limit]]]].
     assert(Equal:count=otherCount)by congruence;rewrite Equal;exact Number.
   + cbn[heap];rewrite LastHeader,Header;reflexivity.
Qed.
End AguaLFrontInductiveRuleListEntry.
Print Assumptions AguaLFrontInductiveRuleListEntry.ind_rule_list_result.
