(** Each actual rule-list append hydrates its fresh physical record from the
    strict child parser, with the exact enclosing loop cursor afterward. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted AguaLFrontInputList
 ScanTypes ScanCursorResult ScanCursorRule AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveFieldAllocExecution
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectListFlags AguaLFrontInductiveObjectListAppend
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleSeen AguaLFrontInductiveRuleHydrationEntry.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted AguaLFrontInputList
 ScanTypes ScanCursorResult AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveFieldAllocExecution
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectListFlags AguaLFrontInductiveObjectListAppend
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleSeen AguaLFrontInductiveRuleHydrationEntry.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleAppendHydration.
Local Opaque U W add.
Theorem ind_rule_append_hydration p calls fuel s final start record ending:
 lookup p "fld_alloc"=Some(exactIndFieldAlloc "ifr_alloc" "ifl_alloc")->
 lookup p "ifr_alloc"=Some(exactWorkAlloc 70)->lookup p "ifl_alloc"=Some(exactWorkAlloc 71)->
 lookup p "ind_obj"=Some exactIndObject->IndObjectLexicalLookups p->IndRuleLookups p->
 WordStoreClosed[70;71]%nat calls p->calls "ind_member"=true->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 WorkReady(heap s)71->locals s 1=W 3->locals s 8=W 3->locals s 2=W(Z.of_nat start)->
 ScanCursorRule.scanRule(frontInput(heap s))start=Success record ending->
 IndObjectListAppended p(exec p fuel)s final->
 RuleStored(heap final)(locals final 7)record/\locals final 2=W(Z.of_nat ending).
Proof.
 intros AllocateCode Records Lists ObjectCode Lexical Fields Safe Member Size Ready Kind Width Cursor Parsed
 [allocatedValues[allocated[values[after[Allocate[Object[Progress Final]]]]]]].
 rewrite Kind,Width in Allocate;rewrite Kind,Cursor in Object.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Allocate)|].
 destruct(ind_field_alloc_execution p fuel "fld_alloc" "ifr_alloc" "ifl_alloc" s(W 3)(W 3)
 allocatedValues allocated AllocateCode Records Lists Ready Allocate)
 as(AllocatedLocals & base & Values & Fresh & Header & AllocatedReady & Block & AllocatedFrame & Prefix).
 change(indFieldAllocArray(W 3))with 71%nat in *.
 subst allocatedValues;cbn[hd]in Object,Final.
 change(indObjectFlagsMemory(heap allocated)(W 3)base)with(heap allocated)in Object.
 assert(AllocatedSize:Z.of_nat(List.length(AguaL.bytes(heap allocated)243))<wordModulus).
 { rewrite(word_store_bytes _ _ _ AllocatedFrame);exact Size. }
 assert(AllocatedParsed:ScanCursorRule.scanRule(frontInput(heap allocated))start=Success record ending).
 { unfold frontInput;rewrite(word_store_bytes _ _ _ AllocatedFrame);exact Parsed. }
 destruct(ind_rule_object_hydration p calls(Datatypes.S fuel)"ind_obj"(State(heap allocated)(locals s))start base values after record ending
 ObjectCode Lexical Fields Safe Member AllocatedSize(conj AllocatedReady Block)AllocatedParsed Object)
 as[Returned[Locals[Stored Preserved]]].
 subst final;cbn[heap locals setLoc Nat.eqb];rewrite Returned;cbn[hd];split;[exact Stored|reflexivity].
Qed.
End AguaLFrontInductiveRuleAppendHydration.
Print Assumptions AguaLFrontInductiveRuleAppendHydration.ind_rule_append_hydration.
