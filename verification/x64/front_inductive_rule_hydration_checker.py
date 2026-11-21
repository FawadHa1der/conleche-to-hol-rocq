#!/usr/bin/env python3
"""Bind complete typed rule-object hydration to the exact pinned source program."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r''' From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory ScanTypes ScanCursorResult ScanCursorRule
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen AguaLFrontInductiveRuleHydrationEntry
 AguaCheckerSourceProgram AguaCheckerFrontInductiveRuleOwnership AguaCheckerFrontInductiveObject AguaCheckerFrontInductiveFieldFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory ScanTypes ScanCursorResult
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen AguaLFrontInductiveRuleHydrationEntry.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_rule_object_hydration fuel s start base returned final record ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RuleOwned(heap s)base->
 ScanCursorRule.scanRule(AguaLFrontInputList.AguaLFrontInputList.frontInput(heap s))start=Success record ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_obj"[W(Z.of_nat start);W 3;base]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RuleStored(heap final)base record/\
 RulePreserved(heap s)(heap final)base.
Proof. apply ind_rule_object_hydration with(calls:=checkerInductiveFieldCalls);
 [exact checker_inductive_object_lookup|exact checker_inductive_object_lexical|exact checker_inductive_rule_lookups|
 exact checker_inductive_object_program_closed|exact checker_inductive_object_member_allowed]. Qed.
Theorem checker_inductive_rule_object_fields fuel s start base returned final record ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RuleOwned(heap s)base->
 ScanCursorRule.scanRule(AguaLFrontInputList.AguaLFrontInputList.frontInput(heap s))start=Success record ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_obj"[W(Z.of_nat start);W 3;base]s=Ok(returned,final)->
 readWord(heap final)(tier0 71)(add base(W 0))=W(Z.of_nat(ruleCtor record))/\
 readWord(heap final)(tier0 71)(add base(W 1))=W(Z.of_nat(ruleNfields record))/\
 readWord(heap final)(tier0 71)(add base(W 2))=W(Z.of_nat(ruleRhs record)).
Proof.
 intros Size Owned Parsed Run.
 destruct(checker_inductive_rule_object_hydration fuel s start base returned final record ending Size Owned Parsed Run)as[_[_[Stored _]]].
 split;[exact(proj1(Stored 0%nat ltac:(repeat constructor)))|split;
 [exact(proj1(Stored 1%nat ltac:(repeat constructor)))|exact(proj1(Stored 2%nat ltac:(repeat constructor)))]].
Qed.
Print Assumptions checker_inductive_rule_object_hydration.
Print Assumptions checker_inductive_rule_object_fields.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveRuleHydration.v').write_text(TEXT)
    print('Generated exact original rule-object to complete typed RuleRec hydration.')

if __name__=='__main__':main()
