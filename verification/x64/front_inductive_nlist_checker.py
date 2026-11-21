#!/usr/bin/env python3
"""Bind original inductive parameter/all list branches to exact source-pointer semantics."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList ScanCursorResult ScanCursorNatList AguaLFrontSourceConstantPayload
 AguaLFrontInductiveNListCode AguaLFrontInductiveNListPointer AguaCheckerSourceProgram AguaCheckerFrontSubValues
 AguaCheckerFrontDecimalLeaves AguaCheckerFrontInductiveFieldPut @PART@.
Import ListNotations X64Words AguaL AguaLFrontInputList ScanCursorResult AguaLFrontSourceConstantPayload
 AguaLFrontInductiveNListCode AguaLFrontInductiveNListPointer.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_nlist_definition:AguaCheckerSourceFn@INDEX@=exactIndNList.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_nlist_lookup:lookup AguaCheckerSourceProgram "ind_nlist"=Some exactIndNList.
Proof. rewrite <-checker_inductive_nlist_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_nlist_pointer fuel s kind base start offset returned final(keep:bool)ids ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"ind_nlist"
 [kind;base;start;if keep then W 3 else W 4;offset]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\
 heap final=indNListPointerMemory(heap s)kind base offset keep start/\ListPointer(heap final)start ids.
Proof. apply ind_nlist_pointer;[exact checker_inductive_nlist_lookup|exact checker_nat_list_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup|exact checker_inductive_field_put_lookup]. Qed.
Print Assumptions checker_inductive_nlist_pointer.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);i=next(i for i,f in enumerate(functions)if f[0]=='ind_nlist')
 text=TEXT.replace('@PART@',f'AguaCheckerSourcePart{i//32:03d}').replace('@INDEX@',f'{i:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveNList.v').write_text(text)
 print('Generated exact original inductive parameter and all-list pointer/endpoint correspondence.')
if __name__=='__main__':main()
