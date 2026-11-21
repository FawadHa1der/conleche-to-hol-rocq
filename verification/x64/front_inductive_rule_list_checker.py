#!/usr/bin/env python3
"""Bind complete ordered typed rule-list hydration and allocation to the exact pinned source."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList ScanTypes ScanCursorResult ScanCursorRuleList
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRuleVector AguaLFrontInductiveRuleListEntry AguaLFrontInductiveRuleListHydrationEntry
 AguaCheckerSourceProgram AguaCheckerFrontInductiveRuleOwnership AguaCheckerFrontInductiveObject AguaCheckerFrontInductiveObjectList
 AguaCheckerFrontInductiveFieldFrame AguaCheckerFrontInductiveFieldAlloc AguaCheckerFrontInductiveWorkspace AguaCheckerFrontInductiveSize.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList ScanTypes ScanCursorResult
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRuleVector AguaLFrontInductiveRuleListEntry AguaLFrontInductiveRuleListHydrationEntry.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_rule_list_allocation fuel s start returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkReady(heap s)71->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_list"[start;W 3]s=Ok(returned,final)->
 WorkReady(heap final)71/\WordStoreFrame[71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0))/\
 exists base count ending objects,returned=[base;count;ending]/\
 U base=U(readWord(heap s)(tier0 71)(W 0))+1/\U count=Z.of_nat objects/\
 U(readWord(heap final)(tier0 71)(W 0))=U(readWord(heap s)(tier0 71)(W 0))+3*Z.of_nat objects.
Proof.
 apply ind_rule_list_result with(calls:=checkerInductiveFieldCalls);
 [exact checker_inductive_object_list_lookup|exact checker_inductive_size_lookup|exact checker_inductive_field_alloc_lookup|
 exact(checker_work_allocate_lookup true)|exact(checker_work_allocate_lookup false)|exact checker_inductive_object_lookup|
 exact checker_inductive_object_lexical|exact checker_inductive_rule_lookups|exact checker_inductive_object_program_closed|exact checker_inductive_object_member_allowed].
Qed.
Theorem checker_inductive_rule_list_hydration fuel s start returned final records ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkReady(heap s)71->
 ScanCursorRuleList.scanRules(frontInput(heap s))start=Success records ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_list"[W(Z.of_nat start);W 3]s=Ok(returned,final)->
 exists base,returned=[base;W(Z.of_nat(List.length records));W(Z.of_nat ending)]/\
 U base=U(readWord(heap s)(tier0 71)(W 0))+1/\RuleVector(heap final)base records/\
 Z.of_nat(List.length records)<wordModulus.
Proof.
 apply ind_rule_list_hydration with(calls:=checkerInductiveFieldCalls);
 [exact checker_inductive_object_list_lookup|exact checker_inductive_size_lookup|exact checker_inductive_field_alloc_lookup|
 exact(checker_work_allocate_lookup true)|exact(checker_work_allocate_lookup false)|exact checker_inductive_object_lookup|
 exact checker_inductive_object_lexical|exact checker_inductive_rule_lookups|exact checker_inductive_object_program_closed|exact checker_inductive_object_member_allowed].
Qed.
Theorem checker_inductive_rule_list_complete fuel s start returned final records ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkReady(heap s)71->
 ScanCursorRuleList.scanRules(frontInput(heap s))start=Success records ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_list"[W(Z.of_nat start);W 3]s=Ok(returned,final)->
 exists base,returned=[base;W(Z.of_nat(List.length records));W(Z.of_nat ending)]/\
 U base=U(readWord(heap s)(tier0 71)(W 0))+1/\RuleVector(heap final)base records/\
 WorkReady(heap final)71/\WordStoreFrame[71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0))/\
 U(readWord(heap final)(tier0 71)(W 0))=U(readWord(heap s)(tier0 71)(W 0))+3*Z.of_nat(List.length records).
Proof.
 intros Size Ready Parsed Run.
 destruct(checker_inductive_rule_list_allocation fuel s(W(Z.of_nat start))returned final Size Ready Run)
 as[FinalReady[Frame[Prefix[oldBase[count[oldEnd[objects[Returned[Fresh[Count Header]]]]]]]]]].
 destruct(checker_inductive_rule_list_hydration fuel s start returned final records ending Size Ready Parsed Run)
 as[base[Typed[Base[Vector Range]]]].
 assert(CountWord:count=W(Z.of_nat(List.length records)))by congruence.
 rewrite CountWord,U_W,Z.mod_small in Count by lia.
 exists base;split;[exact Typed|split;[exact Base|split;[exact Vector|split;[exact FinalReady|split;[exact Frame|split;[exact Prefix|]]]]]].
 rewrite Header,<-Count;reflexivity.
Qed.
Print Assumptions checker_inductive_rule_list_complete.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveRuleListHydration.v').write_text(TEXT)
    print('Generated exact original rule-list to ordered typed RuleRec vector and complete allocation preservation.')

if __name__=='__main__':main()
