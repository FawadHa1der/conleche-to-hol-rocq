#!/usr/bin/env python3
'Generated original common-parameter selection with source agreement and parser-derived bound.'
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes X64Words AguaL AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeCheckCode
 AguaLFrontInductiveTypeLimits AguaLFrontInductiveTypeCheckSource AguaLInductiveNparams AguaCheckerInductiveParameters AguaCheckerSourceProgram @PARTS@.
Import ListNotations ScanTypes X64Words AguaL AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeCheckCode
 AguaLFrontInductiveTypeLimits AguaLFrontInductiveTypeCheckSource AguaLInductiveNparams .
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_nparams_definition:AguaCheckerSourceFn@REC@=exactViNparams.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_nparams_lookup:lookup AguaCheckerSourceProgram "vi_nparams"=Some exactViNparams.
Proof. rewrite <-checker_inductive_nparams_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.

Theorem checker_inductive_nparams fuel s base records returned final:TypeVector(heap s)base records->
 Forall TypeLimits records->Z.of_nat(List.length records)<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_nparams"[base;W(Z.of_nat(List.length records))]s=Ok(returned,final)->
 final=s/\returned=[W(Z.of_nat(firstTypeParams records))]/\
 Forall(fun record=>typeNumParams record=firstTypeParams records)records/\Z.of_nat(firstTypeParams records)<1000000000000000000.
Proof. apply inductive_nparams;[exact checker_inductive_nparams_lookup|exact checker_inductive_parameters_lookup]. Qed.
Theorem checker_inductive_nparams_source fuel s base records returned final:TypeVector(heap s)base records->
 Forall TypeLimits records->Z.of_nat(List.length records)<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_nparams"[base;W(Z.of_nat(List.length records))]s=Ok(returned,final)->
 final=s/\returned=[W(Z.of_nat(firstTypeParams records))]/\
 forallb(Nat.eqb(firstTypeParams records))(map typeNumParams records)=true/\Z.of_nat(firstTypeParams records)<1000000000000000000.
Proof.
 intros Records Limits CountBound Run.
 destruct(checker_inductive_nparams fuel s base records returned final Records Limits CountBound Run)as[Final[Returned[Params Bound]]].
 split;[exact Final|split;[exact Returned|split;[apply parameters_source;exact Params|exact Bound]]].
Qed.
Print Assumptions checker_inductive_nparams_source.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='vi_nparams')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@REC@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerInductiveNparams.v').write_text(text)
 print('Generated original common-parameter selection with source agreement and parser-derived bound.')
if __name__=='__main__':main()
