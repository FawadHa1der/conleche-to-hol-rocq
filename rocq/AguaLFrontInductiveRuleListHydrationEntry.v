(** The original initialized ind_list invocation hydrates the complete strict
    source RuleRec list into its actual ordered three-word physical vector. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted
 AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveFieldAllocExecution
 AguaLFrontInductiveSizeCode AguaLFrontInductiveSizeExecution AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups
 AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListTrace AguaLFrontInductiveObjectListCount AguaLFrontInductiveObjectListEntry
 AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleListTrace
 AguaLFrontInputList AguaLFrontSourceNatListWords ScanTypes ScanCursorResult ScanCursorRuleList
 AguaLFrontInductiveRuleVector AguaLFrontInductiveRuleListSource AguaLFrontInductiveRuleListSourceEntry AguaLFrontInductiveRuleListHydration.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted
 AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveFieldAllocExecution
 AguaLFrontInductiveSizeCode AguaLFrontInductiveSizeExecution AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups
 AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListTrace AguaLFrontInductiveObjectListCount AguaLFrontInductiveObjectListEntry
 AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleListTrace
 AguaLFrontInputList AguaLFrontSourceNatListWords ScanTypes ScanCursorResult ScanCursorRuleList
 AguaLFrontInductiveRuleVector AguaLFrontInductiveRuleListSource AguaLFrontInductiveRuleListSourceEntry AguaLFrontInductiveRuleListHydration.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleListHydrationEntry.
Local Opaque U W add.
Theorem ind_rule_list_hydration p calls fuel name s start returned final records ending:
 lookup p name=Some exactIndObjectList->lookup p "ind_size"=Some exactIndSize->
 lookup p "fld_alloc"=Some(exactIndFieldAlloc "ifr_alloc" "ifl_alloc")->
 lookup p "ifr_alloc"=Some(exactWorkAlloc 70)->lookup p "ifl_alloc"=Some(exactWorkAlloc 71)->
 lookup p "ind_obj"=Some exactIndObject->IndObjectLexicalLookups p->IndRuleLookups p->
 WordStoreClosed[70;71]%nat calls p->calls "ind_member"=true->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkReady(heap s)71->
 ScanCursorRuleList.scanRules(frontInput(heap s))start=Success records ending->
 invoke p(exec p fuel)name[W(Z.of_nat start);W 3]s=Ok(returned,final)->
 exists base,returned=[base;W(Z.of_nat(List.length records));W(Z.of_nat ending)]/\
 U base=U(readWord(heap s)(tier0 71)(W 0))+1/\RuleVector(heap final)base records/\
 Z.of_nat(List.length records)<wordModulus.
Proof.
 intros Code SizeCode AllocateCode Records Lists ObjectCode Lexical Fields Safe Member Size Ready Parsed Run.
 destruct(rule_list_source_entry _ _ _ _ Parsed)as[Start Source].
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 assert(StartRange:Z.of_nat(Datatypes.S start)<wordModulus)by lia.
 apply invoke_body with(fd:=exactIndObjectList)in Run;[|exact Code].
 destruct Run as[signal[last[Body[Returned Final]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)indObjectListBody(State(heap s)(localsInit[W(Z.of_nat start);W 3]))=Ok(signal,last))in Body.
 destruct(ind_object_list_body p fuel(State(heap s)(localsInit[W(Z.of_nat start);W 3]))signal last Body)
 as[Bound[b[sizeValues[sized[allocationValues[allocated[objects[count[oldEnding[Byte[Open[SizeCall[Allocate[Trace[Signal Count]]]]]]]]]]]]]]].
 change(locals(State(heap s)(localsInit[W(Z.of_nat start);W 3]))1)with(W 3)in SizeCall,Allocate.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ SizeCall)|].
 rewrite(ind_size_invoke p fuel "ind_size"(State(heap s)(localsInit[W(Z.of_nat start);W 3]))(W 3)SizeCode)in SizeCall.
 injection SizeCall as <- <-;change(indSizeValue(W 3))with(W 3)in Allocate;cbn[hd]in Allocate.
 destruct(ind_field_alloc_execution p fuel "fld_alloc" "ifr_alloc" "ifl_alloc"
 (setLoc(State(heap s)(localsInit[W(Z.of_nat start);W 3]))8(W 3))(W 3)(W 0)allocationValues allocated
 AllocateCode Records Lists Ready Allocate)
 as(AllocatedLocals & base & Values & Fresh & Header & AllocatedReady & Block & AllocatedFrame & Prefix).
 change(indFieldAllocArray(W 3))with 71%nat in *;change(U(W 0))with 0 in Header.
 cbn[setLoc heap]in Header,Fresh,AllocatedFrame,Prefix;rewrite Z.add_0_r in Header.
 subst allocationValues;cbn[hd]in Trace,Signal.
 set(ready:=setLoc(setLoc allocated 3 base)2(add(W(Z.of_nat start))(W 1))).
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
 assert(ReadyCursor:Z.to_nat(U(locals ready 2))=Datatypes.S start).
 { unfold ready;cbn[locals setLoc Nat.eqb];rewrite natural_increment,U_W,Z.mod_small by lia;apply Nat2Z.id. }
 assert(ReadyBase:locals ready 3=base)by reflexivity.
 assert(ReadyHeader:U(readWord(heap ready)(tier0 71)(W 0))=U base-1+3*Z.of_nat(List.length([]:list RuleRec))).
 { rewrite ReadyHeap,Header;cbn[List.length Nat2Z.inj_0];lia. }
 assert(ReadySource:ruleListLoop(frontInput(heap ready))(Z.to_nat(U(locals ready 2)))[]true=Some(records,ending)).
 { rewrite ReadyCursor,ReadyHeap;unfold frontInput;rewrite(word_store_bytes _ _ _ AllocatedFrame);exact Source. }
 destruct(ind_rule_list_trace_hydration p calls ready objects signal last AllocateCode Records Lists ObjectCode Lexical Fields Safe Member Trace
 base[]true records ending ReadySize AllocatedReady ReadyKind ReadyWidth ReadyHeader(rule_vector_empty _ _)ReadySource)
 as[total[Hydrated[Vector Number]]].
 cbn[List.length Nat.add]in Number;rewrite ReadyBase in Hydrated.
 destruct(ind_object_trace_counter p ready objects signal last Trace ReadyZero)as[actualCount[actualEnding[Counter[CountValue Limit]]]].
 rewrite Hydrated,ReadyBase in Counter.
 assert(Total:total=actualCount)by congruence.
 assert(TotalWord:total=W(Z.of_nat(List.length records))).
 { rewrite Number,<-CountValue,<-Total;symmetry;apply W_U. }
 rewrite Hydrated in Returned;subst final;cbn[retVal]in Returned;rewrite TotalWord in Returned.
 exists base;split;[exact Returned|split;[exact Fresh|split;[exact Vector|rewrite Number;exact Limit]]].
Qed.
End AguaLFrontInductiveRuleListHydrationEntry.
Print Assumptions AguaLFrontInductiveRuleListHydrationEntry.ind_rule_list_hydration.
