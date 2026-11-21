#!/usr/bin/env python3
"""Derive the exact rule-count range from original recursor member parsing."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult ScanCursorRuleList
 AguaLFrontInductiveWorkCode AguaCheckerSourceProgram AguaCheckerFrontInductiveMemberNested
 AguaCheckerFrontInductiveRecRules AguaCheckerFrontInductiveRuleListHydration.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult AguaLFrontInductiveWorkCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_rec_rules_bound fuel s base position start records ending returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkReady(heap s)71->
 ScanCursorRuleList.scanRules(frontInput(heap s))start=Success records ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 2;base;position;W(Z.of_nat(keyCode kRules));W(Z.of_nat start)]s=Ok(returned,final)->
 Z.of_nat(List.length records)<wordModulus.
Proof.
 intros Size Ready Parsed Run.
 destruct(checker_inductive_member_nested_result fuel s(W 2)base position(W(Z.of_nat(keyCode kRules)))
 (W(Z.of_nat start))(W 9)(W 3)returned final checker_inductive_rec_rules_slot Run)
 as(Progress&Locals&remaining&vector&count&endpoint&objects&after&Fuel&Child&Rest).
 destruct(checker_inductive_rule_list_hydration(Datatypes.S remaining)s start[vector;count;endpoint]after records ending Size Ready Parsed Child)
 as[source[Values[Base[Vector Range]]]];exact Range.
Qed.
Print Assumptions checker_inductive_rec_rules_bound.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveRecRulesBound.v').write_text(TEXT)
 print('Generated original recursor nested member exact rule-count bound.')
if __name__=='__main__':main()
