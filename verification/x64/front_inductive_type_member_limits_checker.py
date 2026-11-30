#!/usr/bin/env python3
"""Carry parser-derived numeric limits through every original type member."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle Scan ScanCursorResult ScanCursorObject ScanCursorObjectReaders ScanCursorNatList ScanCursorIndType
 AguaLFrontInductiveWorkCode AguaLFrontInductiveTypeSourceSlots AguaLFrontInductiveTypeSourceStep
 AguaLFrontInductiveTypePointerValues AguaLFrontInductiveTypeLimits AguaLFrontInductiveTypeLimitsSetters AguaLFrontInductiveTypeNaturalBound
 AguaCheckerSourceProgram AguaCheckerFrontInductiveRuleOwnership .
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanCursorResult ScanCursorObject
 AguaLFrontInductiveWorkCode AguaLFrontInductiveTypeSourceSlots AguaLFrontInductiveTypeSourceStep
 AguaLFrontInductiveTypePointerValues AguaLFrontInductiveTypeLimits AguaLFrontInductiveTypeLimitsSetters AguaLFrontInductiveTypeNaturalBound.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_type_member_limits fuel s base position key start seen record slot next ending returned final:
 TypeLimitsSeen seen record->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(position<start<=List.length(frontInput(heap s)))%nat->
 ScanCursorIndType.fields key=Some slot->read slot(frontInput(heap s))start record=Success next ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 0;base;W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(returned,final)->
 TypeLimitsSeen(Nat.lor seen(mask slot))next.
Proof.
 intros Limits Size Bounds Field Parsed Run.
 destruct(type_source_key_cases key slot Field)as[[index Natural]|[[index Boolean]|[Key|[Key|Key]]]].
 - rewrite(type_natural_source_slot key index Natural)in Field;injection Field as <-.
   cbn[read slotOf]in Parsed;destruct(ScanCursorObjectReaders.natural(frontInput(heap s))start)as[value endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   apply type_limits_natural;[exact(proj1(type_natural_dispatch _ _ Natural))|exact Limits|].
   exact(ind_type_natural_bound AguaCheckerSourceProgram fuel s base position key start index value endpoint returned final checker_inductive_rule_lookups Natural Size Bounds Source Run).
 - rewrite(type_boolean_source_slot key index Boolean)in Field;injection Field as <-.
   cbn[read slotOf]in Parsed;destruct(ScanCursorResult.scanBool(frontInput(heap s))start)as[flag endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   apply type_limits_boolean;[exact(proj1(type_boolean_dispatch _ _ Boolean))|exact Limits].
 - subst key;cbn[ScanCursorIndType.fields]in Field;injection Field as <-.
   cbn[read slotOf]in Parsed;destruct(ScanCursorNatList.scanNatList(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-;apply type_limits_parameters;exact Limits.
 - subst key;cbn[ScanCursorIndType.fields]in Field;injection Field as <-.
   cbn[ScanCursorObjectReaders.slotDrop read slotOf]in Parsed;destruct(ScanCursorNatList.scanNatList(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-;apply type_limits_ignored;exact Limits.
 - subst key;cbn[ScanCursorIndType.fields]in Field;injection Field as <-.
   cbn[read slotOf]in Parsed;destruct(ScanCursorNatList.scanNatList(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-;apply type_limits_ids;exact Limits.
Qed.
Print Assumptions checker_inductive_type_member_limits.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveTypeMemberLimits.v').write_text(TEXT)
 print('Generated exhaustive original type member parser-bound preservation.')
if __name__=='__main__':main()
