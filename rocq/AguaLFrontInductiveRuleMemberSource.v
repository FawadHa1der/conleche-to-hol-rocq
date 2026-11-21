(** A real accepted rule-member invocation stores the strict parser's exact
    natural value and advances the corresponding partial typed record. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanCursorResult ScanCursorObjectReaders
 AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberNatural AguaLFrontInductiveNumCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen
 AguaLFrontInductiveRuleSeenWrite AguaLFrontInductiveRuleSourceSlots.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanCursorResult
 AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberNatural AguaLFrontInductiveNumCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen
 AguaLFrontInductiveRuleSeenWrite AguaLFrontInductiveRuleSourceSlots.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleMemberSource.
Local Opaque U W add.
Theorem ind_rule_member_source p fuel s base position key start index seen record value ending returned final:
 IndRuleLookups p->RuleOwned(heap s)base->RuleSeen(heap s)base seen record->ruleKeyIndex key=Some index->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 (position<start<=List.length(frontInput(heap s)))%nat->
 ScanCursorObjectReaders.natural(frontInput(heap s))start=Success value ending->
 invoke p(exec p fuel)"ind_member"[W 3;base;W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\Z.of_nat value<wordModulus/\
 RulePreserved(heap s)(heap final)base/\
 RuleSeen(heap final)base(Nat.lor seen(2^index))(ruleSet record index value).
Proof.
 intros[Member Slot Numeric SlotNatural Number Digits Read Put]Owned Seen Key Size Bounds Parsed Run.
 destruct(rule_source_slot key index Key)as[Index Meaning].
 destruct(ind_member_natural_source p fuel "ind_member" s(W 3)base position(W(Z.of_nat(keyCode key)))start
 IndLeafNatural(W(Z.of_nat index))(W 0)returned final value ending(or_introl eq_refl)
 Member Slot Meaning Numeric SlotNatural Number Digits Read Put Size Bounds Parsed Run)
 as[Returned[Locals[Range Heap]]].
 change(indNumMemory(heap s)(W 3)base(indLeafCode IndLeafNatural)(W(Z.of_nat index))(W(Z.of_nat value)))
 with(indFieldMemory(heap s)(W 3)base(W(Z.of_nat index))(W(Z.of_nat value)))in Heap.
 split;[exact Returned|split;[exact Locals|split;[exact Range|split]]].
 - rewrite Heap;apply rule_field_preserved;[exact Owned|rewrite rule_index_word by exact Index;lia].
 - rewrite Heap;apply rule_seen_write;assumption.
Qed.
End AguaLFrontInductiveRuleMemberSource.
Print Assumptions AguaLFrontInductiveRuleMemberSource.ind_rule_member_source.
