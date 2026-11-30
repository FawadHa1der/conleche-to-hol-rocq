#!/usr/bin/env python3
'Generated exact original constructor-name contains scan.'
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning
 AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveDuplicateCode AguaLFrontInductiveDuplicateSource AguaLInductiveContains  AguaCheckerSourceProgram @PARTS@.
Import ListNotations X64Words AguaL AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning
 AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveDuplicateCode AguaLFrontInductiveDuplicateSource AguaLInductiveContains.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_contains_definition:AguaCheckerSourceFn@REC@=exactIflContains.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_contains_lookup:lookup AguaCheckerSourceProgram "ifl_contains"=Some exactIflContains.
Proof. rewrite <-checker_inductive_contains_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.

Theorem checker_inductive_contains fuel graph s base target name names start returned final:
 NameStores graph(heap s)->nameScratchOpen graph=false->FrontNameMeaning(heap s)target name->NameVector(heap s)base names->
 Z.of_nat(List.length names)<wordModulus->Z.of_nat start<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ifl_contains"[base;W(Z.of_nat(List.length names));target;W(Z.of_nat start)]s=Ok(returned,final)->
 final=s/\returned=[if namesMemberFrom name names start then W 1 else W 0].
Proof. apply inductive_contains;exact checker_inductive_contains_lookup. Qed.
Print Assumptions checker_inductive_contains.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='ifl_contains')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@REC@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerInductiveContains.v').write_text(text)
 print('Generated exact original constructor-name contains scan.')
if __name__=='__main__':main()
