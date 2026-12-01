#!/usr/bin/env python3
"""Bind exact declaration-record copy and copy-back loops to the pinned checker."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 pairs=[('prep_copy_rec','AguaLPrepCopyRecord','exactPrepCopyRecord'),('prep_back_rec','AguaLPrepBackRecord','exactPrepBackRecord')]
 indices={name:next(i for i,f in enumerate(functions)if f[0]==name)for name,_,_ in pairs}
 text='From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.\nFrom ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepRecordMemory AguaLPrepCopyRecord AguaLPrepBackRecord AguaCheckerSourceProgram '+ ' '.join('AguaCheckerSourcePart'+format(i//32,'03d')for i in sorted(set(indices.values())))+'.\nImport ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepRecordMemory.\nOpen Scope string_scope.\nOpen Scope Z_scope.\nUnset Implicit Arguments.\n'
 for name,module,exact in pairs:
  i=indices[name]
  text+=f'''Theorem checker_{name}_definition:AguaCheckerSourceFn{i:04d}={module}.{exact} "{name}"(W 8).
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some({module}.{exact} "{name}"(W 8)).
Proof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.
'''
 text+=r'''Local Opaque AguaCheckerSourceProgram exec invoke U W recordCopyMemory.
Theorem checker_prep_copy_rec fuel base origin record index s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prep_copy_rec"[base;origin;record;index]s=Ok(values,final)->
 values=[W 0]/\final=State(recordCopyMemory(Z.to_nat(U(W 8)-U index))(heap s)(tier0 200)(tier0 67)(add base(mul(W 8)record))origin index)(locals s).
Proof. apply AguaLPrepCopyRecord.execution;exact checker_prep_copy_rec_lookup. Qed.
Theorem checker_prep_back_rec fuel base record index s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prep_back_rec"[base;record;index]s=Ok(values,final)->
 values=[W 0]/\final=State(recordCopyMemory(Z.to_nat(U(W 8)-U index))(heap s)(tier0 67)(tier0 200)(add(W 1)(mul(W 8)record))(add base(mul(W 8)record))index)(locals s).
Proof. apply AguaLPrepBackRecord.execution;exact checker_prep_back_rec_lookup. Qed.
Print Assumptions checker_prep_copy_rec.
Print Assumptions checker_prep_back_rec.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepRecordCopy.v').write_text(text)
 print('Generated actual declaration-record copy and copy-back execution.')
if __name__=='__main__':main()
