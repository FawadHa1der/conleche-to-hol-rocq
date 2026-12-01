#!/usr/bin/env python3
"""Kernel-check the complete original prelude frontend as a literal-ROM specialization."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from front_parameter_frame_checker import children
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source);bodies={name:body for name,_,_,body in functions}
 def closure(root):
  found={root};todo=[root]
  while todo:
   for name in children(bodies[todo.pop()]):
    if name not in found:found.add(name);todo.append(name)
  return found
 original=closure('front_run');prelude=closure('pre_front_run')
 renamed=sorted(name for name in original if 'pre_'+name in prelude)
 if len(original)!=254 or len(prelude)!=254 or len(renamed)!=96:raise ValueError('source call closure changed')
 names=';'.join('"'+n+'"'for n in sorted(original));clones=';'.join('"'+n+'"'for n in renamed)
 groups=[sorted(original)[i:i+8]for i in range(0,len(original),8)]
 checks=[]
 for i,group in enumerate(groups):
  literal=';'.join('"'+n+'"'for n in group)
  checks.append(f'Lemma checker_prelude_group_{i:03d}: forallb (inputFunctionCheck 243 AguaCheckerSourceData0010 checkerPreludeRename checkerPreludeInputNames AguaCheckerSourceProgram AguaCheckerSourceProgram) [{literal}]=true.\nProof. vm_compute;reflexivity. Qed.')
 checked='\n'.join(checks)
 group_expr=' ++ '.join('['+';'.join('"'+n+'"'for n in group)+']'for group in groups)
 checked_rewrite=', '.join(f'checker_prelude_group_{i:03d}'for i in range(len(groups)))
 text=f'''(** The generator selects names only. The kernel checks each original
  and renamed function lookup, its complete transformed syntax and all calls. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLInputSpecialization AguaLInputEquality AguaLInputCalls
 AguaCheckerSourceData AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLInputSpecialization AguaLInputEquality AguaLInputCalls.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerPreludeInputNames:=[{names}].
Definition checkerPreludeRenamedNames:=[{clones}].
Definition checkerPreludeRename name:=if existsb(String.eqb name)checkerPreludeRenamedNames then String.append "pre_" name else name.
Theorem checker_prelude_rom_length:List.length AguaCheckerSourceData0010=15700%nat.
Proof. vm_compute;reflexivity. Qed.
{checked}
Theorem checker_prelude_specialization_checked:
 inputProgramCheck 243 AguaCheckerSourceData0010 checkerPreludeRename checkerPreludeInputNames AguaCheckerSourceProgram AguaCheckerSourceProgram=true.
Proof.
 unfold inputProgramCheck.
 change(forallb (inputFunctionCheck 243 AguaCheckerSourceData0010 checkerPreludeRename checkerPreludeInputNames AguaCheckerSourceProgram AguaCheckerSourceProgram)({group_expr})=true).
 rewrite !forallb_app, {checked_rewrite};reflexivity.
Qed.
Local Opaque AguaCheckerSourceProgram AguaCheckerSourceData0010.
Theorem checker_prelude_specialization_closed:
 InputClosed 243 AguaCheckerSourceData0010 checkerPreludeRename checkerPreludeInputNames AguaCheckerSourceProgram AguaCheckerSourceProgram.
Proof. apply input_program_closed;exact checker_prelude_specialization_checked. Qed.
Theorem checker_prelude_root_member:In "front_run" checkerPreludeInputNames.
Proof. vm_compute;tauto. Qed.
Theorem checker_prelude_root_name:checkerPreludeRename "front_run"="pre_front_run".
Proof. vm_compute;reflexivity. Qed.
Print Assumptions checker_prelude_specialization_closed.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPreludeInputSpecialization.v').write_text(text)
 print('Generated exact254-function ROM frontend specialization with96 checked renamings.')
if __name__=='__main__':main()
