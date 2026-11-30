#!/usr/bin/env python3
'Generated original parameter-agreement loop with exact source record counts.'
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes X64Words AguaL AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeCheckCode
 AguaLFrontInductiveRecTraversalSource AguaLInductiveParameters AguaCheckerSourceProgram @PARTS@.
Import ListNotations ScanTypes X64Words AguaL AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeCheckCode
 AguaLFrontInductiveRecTraversalSource AguaLInductiveParameters.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_parameters_definition:AguaCheckerSourceFn@REC@=exactViNpGo.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_parameters_lookup:lookup AguaCheckerSourceProgram "vi_np_go"=Some exactViNpGo.
Proof. rewrite <-checker_inductive_parameters_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.

Theorem checker_inductive_parameters fuel s base records params start returned final:TypeVector(heap s)base records->
 Z.of_nat(List.length records)<wordModulus->Z.of_nat start<wordModulus->Z.of_nat params<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_np_go"
 [base;W(Z.of_nat(List.length records));W(Z.of_nat params);W(Z.of_nat start)]s=Ok(returned,final)->
 final=s/\returned=[W 0]/\RecordsCheckedFrom start(fun record=>typeNumParams record=params)records.
Proof. apply inductive_parameters;exact checker_inductive_parameters_lookup. Qed.
Print Assumptions checker_inductive_parameters.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='vi_np_go')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@REC@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerInductiveParameters.v').write_text(text)
 print('Generated original parameter-agreement loop with exact source record counts.')
if __name__=='__main__':main()
