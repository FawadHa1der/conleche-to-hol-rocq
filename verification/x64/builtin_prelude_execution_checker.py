#!/usr/bin/env python3
"""Identify and expose the original built-in prelude execution stages."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);fid=next(i for i,f in enumerate(functions)if f[0]=='builtin_prelude')
 text=fr'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBuiltinPreludeCode AguaLBuiltinPreludeExecution
 AguaCheckerSourceProgram AguaCheckerSourcePart{fid//32:03d}.
Import ListNotations X64Words AguaL AguaLBuiltinPreludeCode AguaLBuiltinPreludeExecution.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_builtin_prelude_definition:AguaCheckerSourceFn{fid:04d}=exactBuiltinPrelude "pre_front_run" "front_reset".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_builtin_prelude_lookup:lookup AguaCheckerSourceProgram "builtin_prelude"=Some(exactBuiltinPrelude "pre_front_run" "front_reset").
Proof. rewrite <-checker_builtin_prelude_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_builtin_prelude_execution fuel s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"builtin_prelude"[]s=Ok(values,final)->
 exists k parsedValues parsed count resetValues resetFinal,
 fuel=Datatypes.S k/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"pre_front_run"[](State(heap s)(localsInit[]))=Ok(parsedValues,parsed)/\
 ld64(heap parsed)(tier0 67)(W 0)=Ok count/\bound(W 240)(words(heap parsed)(tier0 1))=true/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"front_reset"[](preludeMarkedState parsed parsedValues count)=Ok(resetValues,resetFinal)/\
 values=[W 0]/\final=State(heap resetFinal)(locals s).
Proof.
 exact(builtin_prelude_invoke AguaCheckerSourceProgram "builtin_prelude" "pre_front_run" "front_reset" fuel s values final checker_builtin_prelude_lookup).
Qed.
Print Assumptions checker_builtin_prelude_execution.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerBuiltinPreludeExecution.v').write_text(text)
 print('Generated original built-in prelude count-store/reset execution.')
if __name__=='__main__':main()
