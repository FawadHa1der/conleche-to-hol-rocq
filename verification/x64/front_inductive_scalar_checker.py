#!/usr/bin/env python3
"""Bind original inductive Boolean and numeric scalar payload readers to exact source semantics."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
BOOL=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList ScanCursorResult
 AguaLFrontInductiveBoolCode AguaLFrontInductiveBoolSource
 AguaCheckerSourceProgram AguaCheckerFrontLiterals AguaCheckerFrontInductiveFieldPut @PART@.
Import ListNotations X64Words AguaL AguaLFrontInputList ScanCursorResult AguaLFrontInductiveBoolCode AguaLFrontInductiveBoolSource.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_bool_definition:AguaCheckerSourceFn@INDEX@=exactIndBool.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_bool_lookup:lookup AguaCheckerSourceProgram "ind_bool"=Some exactIndBool.
Proof. rewrite <-checker_inductive_bool_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_bool_source fuel s kind base start reader offset returned final flag ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorResult.scanBool(frontInput(heap s))(Z.to_nat(U start))=Success flag ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"ind_bool"
 [kind;base;start;reader;offset]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\heap final=indBoolMemory(heap s)kind base reader offset flag.
Proof. apply ind_bool_source;[exact checker_inductive_bool_lookup|exact checker_scan_bool_lookup|exact checker_match_lit_lookup|exact checker_inductive_field_put_lookup]. Qed.
Print Assumptions checker_inductive_bool_source.
'''
NUM=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList ScanCursorResult ScanCursorObjectReaders
 AguaLFrontInductiveNumCode AguaLFrontInductiveNumSource AguaCheckerSourceProgram AguaCheckerFrontSlotNat
 AguaCheckerFrontReadNatCode AguaCheckerFrontDecimalLeaves AguaCheckerFrontInductiveFieldPut @PART@.
Import ListNotations X64Words AguaL AguaLFrontInputList ScanCursorResult AguaLFrontInductiveNumCode AguaLFrontInductiveNumSource.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_num_definition:AguaCheckerSourceFn@INDEX@=exactIndNum.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_num_lookup:lookup AguaCheckerSourceProgram "ind_num"=Some exactIndNum.
Proof. rewrite <-checker_inductive_num_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_num_source fuel s kind base position index reader offset returned final value ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 (position<index<=List.length(frontInput(heap s)))%nat->
 ScanCursorObjectReaders.natural(frontInput(heap s))index=Success value ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"ind_num"
 [kind;base;W(Z.of_nat position);W(Z.of_nat index);reader;offset]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\Z.of_nat value<wordModulus/\
 heap final=indNumMemory(heap s)kind base reader offset(W(Z.of_nat value)).
Proof. apply ind_num_source;[exact checker_inductive_num_lookup|exact checker_slot_nat_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup|exact checker_read_nat_lookup|exact checker_inductive_field_put_lookup]. Qed.
Print Assumptions checker_inductive_num_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);a.output.mkdir(parents=True,exist_ok=True)
 for name,template,module in [('ind_bool',BOOL,'AguaCheckerFrontInductiveBool'),('ind_num',NUM,'AguaCheckerFrontInductiveNum')]:
  i=next(i for i,f in enumerate(functions)if f[0]==name)
  text=template.replace('@PART@',f'AguaCheckerSourcePart{i//32:03d}').replace('@INDEX@',f'{i:04d}')
  (a.output/(module+'.v')).write_text(text)
 print('Generated exact original inductive scalar payload, endpoint and physical storage correspondence.')
if __name__=='__main__':main()
