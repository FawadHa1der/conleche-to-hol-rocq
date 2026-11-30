#!/usr/bin/env python3
"""Derive all ctor record numeric/count limits from original block ctors parsing."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult ScanCursorIndCtorList
 AguaLFrontInductiveWorkCode AguaLFrontInductiveCtorLimits AguaCheckerSourceProgram AguaCheckerFrontInductiveMemberNested
 AguaCheckerFrontInductiveBlockCtors AguaCheckerFrontInductiveCtorListLimits.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult
 AguaLFrontInductiveWorkCode AguaLFrontInductiveCtorLimits.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_block_ctors_limits fuel s base position start records ending returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkReady(heap s)70->WorkReady(heap s)71->
 ScanCursorIndCtorList.scanIndCtors(frontInput(heap s))start=Success records ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 4;base;position;W(Z.of_nat(keyCode kCtors));W(Z.of_nat start)]s=Ok(returned,final)->Forall CtorLimits records.
Proof.
 intros Size Ready Lists Parsed Run.
 destruct(checker_inductive_member_nested_result fuel s(W 4)base position(W(Z.of_nat(keyCode kCtors)))
 (W(Z.of_nat start))(W 2)(W 1)returned final checker_inductive_block_ctors_slot Run)
 as(Progress&Locals&remaining&vector&count&endpoint&objects&after&Fuel&Child&Rest).
 destruct(checker_inductive_ctor_list_limits(Datatypes.S remaining)s start[vector;count;endpoint]after records ending Size Ready Lists Parsed Child)
 as(source&Values&Base&Vector&Limits&Rest');exact Limits.
Qed.
Print Assumptions checker_inductive_block_ctors_limits.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveBlockCtorsLimits.v').write_text(TEXT)
 print('Generated original block ctors member propagation of all parser-derived ctor record limits.')
if __name__=='__main__':main()
