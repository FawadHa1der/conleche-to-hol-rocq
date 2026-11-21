(** Every actual successful rule member is a recognized source scalar field
    and preserves the owned rule block while storing its computed value. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontSlotNatCode AguaLFrontSlotNatExecution AguaLFrontReadNatValue
 AguaLFrontInductiveSlotCode AguaLFrontInductiveNumCode AguaLFrontInductiveFieldPutCode AguaLFrontInductiveMemberLeaf
 AguaLFrontInductiveMemberUnknown AguaLFrontInductiveMemberNumericExecution AguaLFrontInductiveRuleSlots
 AguaLFrontInductiveRuleWrite AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleLookups.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontSlotNatCode AguaLFrontSlotNatExecution AguaLFrontReadNatValue
 AguaLFrontInductiveSlotCode AguaLFrontInductiveNumCode AguaLFrontInductiveFieldPutCode AguaLFrontInductiveMemberLeaf
 AguaLFrontInductiveMemberUnknown AguaLFrontInductiveMemberNumericExecution AguaLFrontInductiveRuleSlots
 AguaLFrontInductiveRuleWrite AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleLookups.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleMember.
Local Opaque U W add slotNatValue readNatValue.
Theorem ind_rule_member p fuel s base position key start returned final:
 IndRuleLookups p->RuleOwned(heap s)base->
 invoke p(exec p fuel)"ind_member"[W 3;base;position;key;start]s=Ok(returned,final)->
 returned=[slotNatValue(heap s)position start]/\locals final=locals s/\RulePreserved(heap s)(heap final)base/\
 exists offset,indRuleOffset key=Some offset/\U offset<3/\
 heap final=indFieldMemory(heap s)(W 3)base offset(readNatValue(heap s)start(slotNatValue(heap s)position start))/\
 readWord(heap final)(tier0 71)(add base offset)=readNatValue(heap s)start(slotNatValue(heap s)position start).
Proof.
 intros[Member Slot Numeric SlotNatural NumEnd Digits ReadNat Put]Owned Run.
 pose proof(ind_rule_slot key)as Meaning;destruct(indRuleOffset key)as[offset|]eqn:Offset;cbn in Meaning.
 - destruct(ind_member_numeric_execution p fuel "ind_member" s(W 3)base position key start IndLeafNatural offset(W 0)returned final
   (or_introl eq_refl)Member Slot Meaning Numeric SlotNatural NumEnd Digits ReadNat Put Run)
   as[Returned[Locals[Sentinel Heap]]].
   change(indNumMemory(heap s)(W 3)base(indLeafCode IndLeafNatural)offset(readNatValue(heap s)start(slotNatValue(heap s)position start)))
   with(indFieldMemory(heap s)(W 3)base offset(readNatValue(heap s)start(slotNatValue(heap s)position start)))in Heap.
   pose proof(ind_rule_offset_bound key offset Offset)as Bound.
   split;[exact Returned|split;[exact Locals|split]].
   + rewrite Heap;apply rule_field_preserved;assumption.
   + exists offset;split;[reflexivity|split;[exact Bound|split;[exact Heap|]]].
     rewrite Heap;destruct Owned as[Ready Block].
     exact(proj1(proj2(proj2(proj2(ind_rule_write(heap s)base offset _ Ready Block Bound))))).
 - exfalso;exact(ind_member_unknown_rejected p fuel "ind_member" s(W 3)base position key start(W 0)(W 0)returned final Member Slot Meaning Run).
Qed.
End AguaLFrontInductiveRuleMember.
Print Assumptions AguaLFrontInductiveRuleMember.ind_rule_member.
