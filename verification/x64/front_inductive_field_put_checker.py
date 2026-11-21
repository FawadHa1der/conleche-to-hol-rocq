#!/usr/bin/env python3
"""Bind the exact original fld_put primitive to its checked physical write and readback."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveFieldPutExecution AguaCheckerSourceProgram @PART@.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveFieldPutExecution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_field_put_definition:AguaCheckerSourceFn@INDEX@=exactIndFieldPut.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_field_put_lookup:lookup AguaCheckerSourceProgram "fld_put"=Some exactIndFieldPut.
Proof. rewrite <-checker_inductive_field_put_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add bound set64.
Theorem checker_inductive_field_put_execution fuel s kind base offset value:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"fld_put"[kind;base;offset;value]s=
 if bound(add base offset)(words(heap s)(indFieldArray kind))then
 Ok([W 0],State(indFieldMemory(heap s)kind base offset value)(locals s))else Error OutOfBounds.
Proof. apply ind_field_put_invoke;exact checker_inductive_field_put_lookup. Qed.
Local Transparent invoke exec.
Theorem checker_inductive_field_put_readback fuel s kind base offset value returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"fld_put"[kind;base;offset;value]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\
 readWord(heap final)(indFieldArray kind)(add base offset)=value/\
 heap final=indFieldMemory(heap s)kind base offset value.
Proof.
 destruct fuel as[|fuel].
 - unfold invoke;rewrite checker_inductive_field_put_lookup;discriminate.
 - rewrite checker_inductive_field_put_execution.
   destruct(bound(add base offset)(words(heap s)(indFieldArray kind)))eqn:Bound;[|discriminate].
   intro Run;injection Run as Values Final;subst returned final;split;[reflexivity|split;[reflexivity|split;[|reflexivity]]].
   cbn[heap];unfold indFieldMemory;apply read_word_here;exact Bound.
Qed.
Print Assumptions checker_inductive_field_put_execution.
Print Assumptions checker_inductive_field_put_readback.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);i=next(i for i,f in enumerate(functions)if f[0]=='fld_put')
 text=TEXT.replace('@PART@',f'AguaCheckerSourcePart{i//32:03d}').replace('@INDEX@',f'{i:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveFieldPut.v').write_text(text)
 print('Generated exact fld_put direct execution and actual physical field readback.')
if __name__=='__main__':main()
