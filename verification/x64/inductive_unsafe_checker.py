#!/usr/bin/env python3
'Generated original unsafe-type rejection and exact source safety predicate.'
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes X64Words AguaL AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeCheckCode
 AguaLFrontInductiveRecTraversalSource AguaLFrontInductiveTypeCheckSource AguaLInductiveUnsafe AguaCheckerSourceProgram @PARTS@.
Import ListNotations ScanTypes X64Words AguaL AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeCheckCode
 AguaLFrontInductiveRecTraversalSource AguaLFrontInductiveTypeCheckSource AguaLInductiveUnsafe.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_unsafe_definition:AguaCheckerSourceFn@REC@=exactViUnsafe.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_unsafe_lookup:lookup AguaCheckerSourceProgram "vi_unsafe"=Some exactViUnsafe.
Proof. rewrite <-checker_inductive_unsafe_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.

Theorem checker_inductive_unsafe fuel s base records start returned final:TypeVector(heap s)base records->
 Z.of_nat(List.length records)<wordModulus->Z.of_nat start<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_unsafe"[base;W(Z.of_nat(List.length records));W(Z.of_nat start)]s=Ok(returned,final)->
 final=s/\returned=[W 0]/\RecordsCheckedFrom start(fun record=>typeIsUnsafe record=false)records.
Proof. apply inductive_unsafe;exact checker_inductive_unsafe_lookup. Qed.
Theorem checker_inductive_unsafe_source fuel s base records returned final:TypeVector(heap s)base records->
 Z.of_nat(List.length records)<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_unsafe"[base;W(Z.of_nat(List.length records));W 0]s=Ok(returned,final)->
 final=s/\returned=[W 0]/\existsb typeIsUnsafe records=false.
Proof.
 intros Records CountBound Run.
 destruct(checker_inductive_unsafe fuel s base records 0 returned final Records CountBound ltac:(unfold wordModulus;lia)Run)
  as[Final[Returned Checked]].
 split;[exact Final|split;[exact Returned|apply safe_source;apply checked_records_all;exact Checked]].
Qed.
Print Assumptions checker_inductive_unsafe_source.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='vi_unsafe')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@REC@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerInductiveUnsafe.v').write_text(text)
 print('Generated original unsafe-type rejection and exact source safety predicate.')
if __name__=='__main__':main()
