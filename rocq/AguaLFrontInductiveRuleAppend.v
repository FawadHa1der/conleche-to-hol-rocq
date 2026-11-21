(** Each real rule-list append allocates exactly three contiguous words,
    completes the original object call, and retains all earlier records.
    The append relation is derived from actual source iterations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveFieldAllocExecution
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectListFlags AguaLFrontInductiveObjectListAppend
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleObject.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveFieldAllocExecution
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectListFlags AguaLFrontInductiveObjectListAppend
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleObject.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleAppend.
Local Opaque U W add.
Theorem ind_rule_append p calls fuel s final:
 lookup p "fld_alloc"=Some(exactIndFieldAlloc "ifr_alloc" "ifl_alloc")->
 lookup p "ifr_alloc"=Some(exactWorkAlloc 70)->lookup p "ifl_alloc"=Some(exactWorkAlloc 71)->
 lookup p "ind_obj"=Some exactIndObject->IndObjectLexicalLookups p->IndRuleLookups p->
 WordStoreClosed[70;71]%nat calls p->calls "ind_member"=true->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 WorkReady(heap s)71->locals s 1=W 3->locals s 8=W 3->
 IndObjectListAppended p(exec p fuel)s final->
 WorkReady(heap final)71/\
 U(readWord(heap final)(tier0 71)(W 0))=U(readWord(heap s)(tier0 71)(W 0))+3/\
 WordStoreFrame[71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0))/\
 U(locals final 7)=U(readWord(heap s)(tier0 71)(W 0))+1/\RuleOwned(heap final)(locals final 7).
Proof.
 intros AllocateCode Records Lists ObjectCode Lexical Fields Safe Member Size Ready Kind Width
 [allocatedValues[allocated[values[after[Allocate[Object[Progress Final]]]]]]].
 rewrite Kind,Width in Allocate;rewrite Kind in Object.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Allocate)|].
 destruct(ind_field_alloc_execution p fuel "fld_alloc" "ifr_alloc" "ifl_alloc" s(W 3)(W 3)
 allocatedValues allocated AllocateCode Records Lists Ready Allocate)
 as(AllocatedLocals & base & Values & Fresh & Header & AllocatedReady & Block & AllocatedFrame & Prefix).
 change(indFieldAllocArray(W 3))with 71%nat in *;change(U(W 3))with 3 in Header.
 subst allocatedValues;cbn[hd]in Object,Final.
 change(indObjectFlagsMemory(heap allocated)(W 3)base)with(heap allocated)in Object.
 assert(AllocatedSize:Z.of_nat(List.length(AguaL.bytes(heap allocated)243))<wordModulus).
 { rewrite(word_store_bytes _ _ _ AllocatedFrame);exact Size. }
 pose proof(ind_rule_object_preserved p calls(Datatypes.S fuel)"ind_obj"(State(heap allocated)(locals s))
 (locals s 2)base values after ObjectCode Lexical Fields Safe Member AllocatedSize(conj AllocatedReady Block)Object)as Preserved.
 destruct Preserved as[AfterOwned AfterHeader AfterFrame Outside].
 cbn[heap]in AfterHeader,AfterFrame,Outside.
 subst final;cbn[heap locals setLoc Nat.eqb].
 split;[exact(proj1 AfterOwned)|split;[rewrite AfterHeader;exact Header|split]].
 - eapply word_store_trans;[exact AllocatedFrame|exact AfterFrame].
 - split;[|split;assumption].
   intros index Bound;rewrite Outside;[apply Prefix;exact Bound|left;lia].
Qed.
End AguaLFrontInductiveRuleAppend.
Print Assumptions AguaLFrontInductiveRuleAppend.ind_rule_append.
