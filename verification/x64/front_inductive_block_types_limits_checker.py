#!/usr/bin/env python3
"""Derive all type record numeric/count limits from original block types parsing."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult ScanCursorIndTypeList
 AguaLFrontInductiveWorkCode AguaLFrontInductiveTypeLimits AguaCheckerSourceProgram AguaCheckerFrontInductiveMemberNested
 AguaCheckerFrontInductiveBlockTypes AguaCheckerFrontInductiveTypeListLimits.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult
 AguaLFrontInductiveWorkCode AguaLFrontInductiveTypeLimits.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_block_types_limits fuel s base position start records ending returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkReady(heap s)70->WorkReady(heap s)71->
 ScanCursorIndTypeList.scanIndTypes(frontInput(heap s))start=Success records ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 4;base;position;W(Z.of_nat(keyCode kTypes));W(Z.of_nat start)]s=Ok(returned,final)->Forall TypeLimits records.
Proof.
 intros Size Ready Lists Parsed Run.
 destruct(checker_inductive_member_nested_result fuel s(W 4)base position(W(Z.of_nat(keyCode kTypes)))
 (W(Z.of_nat start))(W 0)(W 0)returned final checker_inductive_block_types_slot Run)
 as(Progress&Locals&remaining&vector&count&endpoint&objects&after&Fuel&Child&Rest).
 destruct(checker_inductive_type_list_limits(Datatypes.S remaining)s start[vector;count;endpoint]after records ending Size Ready Lists Parsed Child)
 as(source&Values&Base&Vector&Limits&Rest');exact Limits.
Qed.
Print Assumptions checker_inductive_block_types_limits.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveBlockTypesLimits.v').write_text(TEXT)
 print('Generated original block types member propagation of all parser-derived type record limits.')
if __name__=='__main__':main()
