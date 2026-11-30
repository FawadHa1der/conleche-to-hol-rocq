#!/usr/bin/env python3
"""Prove original vi_nested computes the exact source nested-type predicate."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInductiveTypeVector AguaLFrontInductiveRecTraversalCode
 AguaLFrontInductiveNestedSource AguaLInductiveNested AguaCheckerSourceProgram @PARTS@.
Import ListNotations X64Words AguaL AguaLFrontInductiveTypeVector AguaLFrontInductiveRecTraversalCode
 AguaLFrontInductiveNestedSource AguaLInductiveNested.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_nested_definition:AguaCheckerSourceFn@REC@=exactViNested.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_nested_lookup:lookup AguaCheckerSourceProgram "vi_nested"=Some exactViNested.
Proof. rewrite <-checker_inductive_nested_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_nested fuel s base records start returned final:TypeVector(heap s)base records->
 Z.of_nat(List.length records)<wordModulus->Z.of_nat start<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_nested"[base;W(Z.of_nat(List.length records));W(Z.of_nat start)]s=Ok(returned,final)->
 final=s/\returned=[if nestedFrom records start then W 1 else W 0].
Proof. apply inductive_nested;exact checker_inductive_nested_lookup. Qed.
Print Assumptions checker_inductive_nested.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='vi_nested')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@REC@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerInductiveNested.v').write_text(text)
 print('Generated original nested-type scan and exact source predicate proof.')
if __name__=='__main__':main()
