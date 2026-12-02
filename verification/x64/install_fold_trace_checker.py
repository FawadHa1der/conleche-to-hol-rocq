#!/usr/bin/env python3
"""Bind the original installation fold and dispatcher to their actual call trace."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,fs=read_program(source);indices={name:next(i for i,f in enumerate(fs)if f[0]==name)for name in ['install_fold_go','install_fold_next']}
 text='''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLInstallFoldNext AguaLInstallFoldTrace AguaCheckerSourceProgram
'''+ ' '.join('AguaCheckerSourcePart'+f'{i:03d}'for i in sorted({v//32 for v in indices.values()}))+'''.
Import ListNotations X64Words AguaL AguaLInstallFoldNext.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
'''
 for name,definition in [('install_fold_go','goFunction "install_fold_next"'),('install_fold_next','nextFunction "install_fold_go" "install_decl_step"')]:
  i=indices[name];text+=f'''Theorem checker_{name}_definition:AguaCheckerSourceFn{i:04d}={definition}.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some({definition}).
Proof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.
'''
 text+='''Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_install_fold_trace fuel index limit accumulator s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_fold_go"[index;limit;accumulator]s=Ok(values,final)->
 exists result,values=[result]/\\locals final=locals s/\\
 AguaLInstallFoldTrace.Run AguaCheckerSourceProgram "install_decl_step" index limit accumulator(heap s)result(heap final).
Proof.
 intro Run;exact(AguaLInstallFoldTrace.execution AguaCheckerSourceProgram fuel "install_fold_go" "install_fold_next" "install_decl_step"
  index limit accumulator s values final checker_install_fold_go_lookup checker_install_fold_next_lookup Run).
Qed.
Print Assumptions checker_install_fold_trace.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerInstallFoldTrace.v').write_text(text)
 i=next(i for i,f in enumerate(fs)if f[0]=='install_decl_step')
 guarded=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLInstallDeclGuard AguaCheckerSourceProgram AguaCheckerSourcePart{i//32:03d}.
Import ListNotations X64Words AguaL AguaLInstallDeclGuard.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_install_decl_guard_definition:AguaCheckerSourceFn{i:04d}=stepFunction "and_pin_ok" "install_step".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_install_decl_guard_lookup:lookup AguaCheckerSourceProgram "install_decl_step"=Some(stepFunction "and_pin_ok" "install_step").
Proof. rewrite <-checker_install_decl_guard_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_install_decl_guard fuel index accumulator s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_decl_step"[index;accumulator]s=Ok(values,final)->
 exists k guardStart checked middle actionStart returned last,
 fuel=Datatypes.S k/\\heap guardStart=heap s/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"and_pin_ok"[index]guardStart=Ok(checked,middle)/\\hd(W 0)checked<>W 0/\\
 heap actionStart=heap middle/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"install_step"[index;accumulator]actionStart=Ok(returned,last)/\\
 values=[hd(W 0)returned]/\\heap final=heap last/\\locals final=locals s.
Proof.
 intro Run;exact(AguaLInstallDeclGuard.execution AguaCheckerSourceProgram fuel "install_decl_step" "and_pin_ok" "install_step"
  index accumulator s values final checker_install_decl_guard_lookup Run).
Qed.
Print Assumptions checker_install_decl_guard.
'''
 (a.output/'AguaCheckerInstallDeclGuard.v').write_text(guarded)
 print('Generated exact installation dispatch/fold bindings; not compiled.')
if __name__=='__main__':main()
