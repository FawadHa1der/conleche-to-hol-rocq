#!/usr/bin/env python3
"""Kernel-check the complete ground-hoist write footprint and source-store lifetime."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
from front_parameter_frame_checker import children

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);bodies={n:b for n,_,_,b in functions};selected={'hoist_nat_op_ground'};pending=list(selected)
 while pending:
  for n in children(bodies[pending.pop()]):
   if n not in selected:selected.add(n);pending.append(n)
 names=';'.join('"'+n+'"'for n in sorted(selected))
 text=f'''From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import AguaL AguaLHoistFrame AguaLHoistEffects AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLHoistSourceState AguaCheckerSourceProgram.
Import ListNotations AguaL AguaLHoistFrame AguaLHoistEffects AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLHoistSourceState.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerHoistNames:=[{names}].
Definition checkerHoistCalls name:=existsb(String.eqb name)checkerHoistNames.
Theorem checker_hoist_effects_safe:
 forallb(fun entry=>negb(checkerHoistCalls(fst entry))||hoistSafeb checkerHoistCalls(body(snd entry)))AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_hoist_effects_closed:HoistClosed checkerHoistCalls AguaCheckerSourceProgram.
Proof.
 apply hoist_program_closed;exact checker_hoist_effects_safe.
Qed.
Theorem checker_hoist_source_frame name fuel args s values final:
 In name checkerHoistNames->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 locals final=locals s/\\HoistFrame(heap s)(heap final).
Proof.
 intros Member Run;apply(hoist_invoke_frame checkerHoistCalls AguaCheckerSourceProgram name fuel args s values final checker_hoist_effects_closed);[|exact Run].
 unfold checkerHoistCalls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl].
Qed.
'''
 for name in sorted(selected):
  text+=f'''Theorem checker_hoist_effects_{name}_member:In "{name}" checkerHoistNames.
Proof. vm_compute;tauto. Qed.
'''
 text+=r'''Theorem checker_hoist_source_state names levels lists graph persistent scratch handles nameHandles levelHandles st declarations
 name fuel args s values final:
 In name checkerHoistNames->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)declarations->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 locals final=locals s/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)declarations/\HoistFrame(heap s)(heap final).
Proof.
 intros Member State Ready Arena Run;destruct(checker_hoist_source_frame name fuel args s values final Member Run)as[Locals Frame].
 split;[exact Locals|split].
 - exact(hoist_source names levels lists graph persistent scratch(heap s)(heap final)handles nameHandles levelHandles st State Frame).
 - split;[exact(hoist_parameters(heap s)(heap final)Frame Ready)|split;[|exact Frame]].
   exact(hoist_declarations names levels lists graph persistent scratch(heap s)(heap final)handles nameHandles levelHandles st declarations State Frame Ready Arena).
Qed.
Print Assumptions checker_hoist_source_frame.
Print Assumptions checker_hoist_source_state.
''' 
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistEffects.v').write_text(text)
 print('Generated whole ground-hoist source-store lifetime for',len(selected),'exact functions.')
if __name__=='__main__':main()
