#!/usr/bin/env python3
"""Connect the pinned original reverse lookup to its greatest matching physical index."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInductiveFindLastCode AguaLFrontInductiveFindLastExecution
 AguaLFrontInductiveFindLastIndex AguaCheckerSourceProgram @PARTS@.
Import ListNotations X64Words AguaL AguaLFrontInductiveFindLastCode AguaLFrontInductiveFindLastExecution AguaLFrontInductiveFindLastIndex.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_find_last_definition:AguaCheckerSourceFn@FIND@=exactIndFindLast.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_find_last_lookup:lookup AguaCheckerSourceProgram "ifl_find_last"=Some exactIndFindLast.
Proof. rewrite <-checker_inductive_find_last_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add sub.
Theorem checker_inductive_find_last fuel s base target count returned final:
 Z.of_nat count<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ifl_find_last"[base;target;W(Z.of_nat count)]s=Ok(returned,final)->
 final=s/\returned=match lastIndex(heap s)base target count with
 |None=>[W 0;W 0]|Some index=>[W 1;W(Z.of_nat index)]end/\
 Last(heap s)base target count(lastIndex(heap s)base target count).
Proof.
 intros Bound Run;destruct(ind_find_last AguaCheckerSourceProgram fuel checker_inductive_find_last_lookup s base target _ returned final Run)
 as[Final[flag[index[Returned Search]]]];split;[exact Final|split;[|apply greatest]].
 pose proof(natural _ _ _ _ _ _ Search count eq_refl Bound)as Reply.
 destruct(lastIndex(heap s)base target count);destruct Reply as[Flag Index];subst flag index;exact Returned.
Qed.
Print Assumptions checker_inductive_find_last.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='ifl_find_last')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@FIND@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveFindLast.v').write_text(text)
 print('Generated original ifl_find_last refinement to exact greatest matching physical vector index.')
if __name__=='__main__':main()
