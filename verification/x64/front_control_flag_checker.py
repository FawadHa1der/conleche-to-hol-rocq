#!/usr/bin/env python3
"""Kernel-check actual frontend scratch-flag preservation across the full recursive call closure."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
from front_parameter_frame_checker import children
ROOTS=['front_init','front_line','front_run']
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);bodies={name:body for name,_,_,body in functions};selected,pending=set(ROOTS),list(ROOTS)
 while pending:
  for name in children(bodies[pending.pop()]):
   if name not in selected:selected.add(name);pending.append(name)
 names=';'.join('"'+name+'"'for name in sorted(selected))
 text=f'''(** The original complete frontend never writes control flag cell one. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontControlCell AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontControlCell.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition checkerFrontControlNames:=[{names}].
Definition checkerFrontControlCalls name:=existsb(String.eqb name)checkerFrontControlNames.
Theorem checker_front_control_program_safe:
 controlProgramSafeb checkerFrontControlCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_front_control_flag name fuel args s returned final:
 In name checkerFrontControlNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(returned,final)->
 readWord(heap final)(tier0 1)(W 1)=readWord(heap s)(tier0 1)(W 1).
Proof.
 intros Member Run.
 assert(Allowed:checkerFrontControlCalls name=true).
 {{ unfold checkerFrontControlCalls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl]. }}
 exact(call_control_preserved checkerFrontControlCalls AguaCheckerSourceProgram fuel name args s returned final
 (control_program_closed checkerFrontControlCalls AguaCheckerSourceProgram checker_front_control_program_safe)Allowed Run).
Qed.
'''
 for name in ROOTS:
  text+=f'''Theorem checker_{name}_control_member:In "{name}" checkerFrontControlNames.
Proof. vm_compute;tauto. Qed.
'''
 text+='Print Assumptions checker_front_control_flag.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontControlFlag.v').write_text(text)
 print(f'Generated scratch-flag cell preservation for all {len(selected)} actual frontend callees.')
if __name__=='__main__':main()
