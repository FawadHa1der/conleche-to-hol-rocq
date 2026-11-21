#!/usr/bin/env python3
"""Bind full actual rule-object ownership and field readback to the pinned source program."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r''' From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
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
From ConLeche Require Import AguaLFrontInductiveRuleMember AguaLFrontInductiveRuleObject
 AguaCheckerSourceProgram AguaCheckerFrontInductiveMember AguaCheckerFrontInductiveSlot AguaCheckerFrontInductiveNum
 AguaCheckerFrontSlotNat AguaCheckerFrontDecimalLeaves AguaCheckerFrontReadNatCode AguaCheckerFrontInductiveFieldPut
 AguaCheckerFrontInductiveObject AguaCheckerFrontInductiveFieldFrame.
Import AguaLFrontInductiveRuleMember AguaLFrontInductiveRuleObject.
Theorem checker_inductive_rule_lookups:IndRuleLookups AguaCheckerSourceProgram.
Proof. constructor;[exact checker_inductive_member_lookup|exact checker_inductive_slot_lookup|
 exact checker_inductive_num_lookup|exact checker_slot_nat_lookup|exact checker_num_end_lookup|
 exact checker_skip_digits_lookup|exact checker_read_nat_lookup|exact checker_inductive_field_put_lookup]. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W slotNatValue readNatValue.
Theorem checker_inductive_rule_member fuel s base position key start returned final:
 RuleOwned(heap s)base->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"[W 3;base;position;key;start]s=Ok(returned,final)->
 returned=[slotNatValue(heap s)position start]/\locals final=locals s/\RulePreserved(heap s)(heap final)base/\
 exists offset,indRuleOffset key=Some offset/\U offset<3/\
 heap final=indFieldMemory(heap s)(W 3)base offset(readNatValue(heap s)start(slotNatValue(heap s)position start))/\
 readWord(heap final)(tier0 71)(add base offset)=readNatValue(heap s)start(slotNatValue(heap s)position start).
Proof. apply ind_rule_member;exact checker_inductive_rule_lookups. Qed.
Theorem checker_inductive_rule_object_preserved fuel s start base returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RuleOwned(heap s)base->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_obj"[start;W 3;base]s=Ok(returned,final)->RulePreserved(heap s)(heap final)base.
Proof. apply ind_rule_object_preserved with(calls:=checkerInductiveFieldCalls);
 [exact checker_inductive_object_lookup|exact checker_inductive_object_lexical|exact checker_inductive_rule_lookups|
 exact checker_inductive_object_program_closed|exact checker_inductive_object_member_allowed]. Qed.
Print Assumptions checker_inductive_rule_member.
Print Assumptions checker_inductive_rule_object_preserved.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveRuleOwnership.v').write_text(TEXT)
    print('Generated original rule-member writes and full rule-object workspace/header preservation.')

if __name__=='__main__':main()
