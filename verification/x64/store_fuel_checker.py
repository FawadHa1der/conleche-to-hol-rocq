#!/usr/bin/env python3
"""Bind actual control summation and store fuel to exact read-only computation."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStoreFuelCode AguaLControlSum AguaLStoreFuel AguaCheckerSourceProgram @PARTS@.
Import ListNotations X64Words AguaL AguaLStoreFuelCode AguaLControlSum AguaLStoreFuel.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_control_sum_definition:AguaCheckerSourceFn@SUM@=exactControlSum.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_store_fuel_definition:AguaCheckerSourceFn@FUEL@=exactStoreFuel.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_control_sum_lookup:lookup AguaCheckerSourceProgram "ctl_sum"=Some exactControlSum.
Proof. rewrite <-checker_control_sum_definition;vm_compute;reflexivity. Qed.
Theorem checker_store_fuel_lookup:lookup AguaCheckerSourceProgram "store_fuel"=Some exactStoreFuel.
Proof. rewrite <-checker_store_fuel_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_control_sum fuel s start count returned final:
 Z.of_nat count<wordModulus->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ctl_sum"[start;W(Z.of_nat count)]s=Ok(returned,final)->
 final=s/\returned=[controlSum(heap s)start count].
Proof. exact(control_sum AguaCheckerSourceProgram fuel checker_control_sum_lookup s start count returned final). Qed.
Theorem checker_store_fuel fuel s returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"store_fuel"[]s=Ok(returned,final)->
 final=s/\returned=[storeFuel(heap s)].
Proof. exact(store_fuel AguaCheckerSourceProgram fuel s returned final checker_control_sum_lookup checker_store_fuel_lookup). Qed.
Print Assumptions checker_control_sum.
Print Assumptions checker_store_fuel.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);indices={key:next(i for i,f in enumerate(functions)if f[0]==name)for key,name in [('SUM','ctl_sum'),('FUEL','store_fuel')]}
 text=TEXT.replace('@PARTS@',' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({v//32 for v in indices.values()})))
 for key,index in indices.items():text=text.replace('@'+key+'@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerStoreFuel.v').write_text(text)
 print('Generated exact original control sum and store fuel endpoints.')
if __name__=='__main__':main()
