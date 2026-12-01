#!/usr/bin/env python3
"""Bind the entire record-copy and copy-back traversals to the original checker."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 pairs=[('prep_copy','AguaLPrepCopy','exactPrepCopy','prep_copy_rec'),('prep_back','AguaLPrepBack','exactPrepBack','prep_back_rec')]
 indices={name:next(i for i,f in enumerate(functions)if f[0]==name)for name,_,_,_ in pairs}
 text='From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.\nFrom ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepCopy AguaLPrepBack AguaCheckerPrepRecordCopy AguaCheckerSourceProgram '+ ' '.join('AguaCheckerSourcePart'+format(i,'03d')for i in sorted({i//32 for i in indices.values()}))+'.\nImport ListNotations X64Words AguaL AguaLArenaMemory.\nOpen Scope string_scope.\nOpen Scope Z_scope.\nUnset Implicit Arguments.\n'
 for name,module,exact,record in pairs:
  i=indices[name]
  text+=f'''Theorem checker_{name}_definition:AguaCheckerSourceFn{i:04d}={module}.{exact} "{name}" "{record}"(W 8).
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some({module}.{exact} "{name}" "{record}"(W 8)).
Proof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.
'''
 text+=r'''Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_prep_copy fuel out count buffer index s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prep_copy"[out;count;buffer;index]s=Ok(values,final)->
 values=[W 0]/\final=State(AguaLPrepCopy.prepCopyMemory(W 8)(Z.to_nat(U count-U index))(heap s)out buffer index)(locals s).
Proof. apply(AguaLPrepCopy.execution AguaCheckerSourceProgram fuel "prep_copy" "prep_copy_rec"(W 8));[exact checker_prep_copy_lookup|exact checker_prep_copy_rec_lookup]. Qed.
Theorem checker_prep_back fuel buffer count index s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prep_back"[buffer;count;index]s=Ok(values,final)->
 values=[W 0]/\final=State(AguaLPrepBack.prepBackMemory(W 8)(Z.to_nat(U count-U index))(heap s)buffer index)(locals s).
Proof. apply(AguaLPrepBack.execution AguaCheckerSourceProgram fuel "prep_back" "prep_back_rec"(W 8));[exact checker_prep_back_lookup|exact checker_prep_back_rec_lookup]. Qed.
Print Assumptions checker_prep_copy.
Print Assumptions checker_prep_back.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepCopy.v').write_text(text)
 print('Generated actual complete record-copy and copy-back execution.')
if __name__=='__main__':main()
