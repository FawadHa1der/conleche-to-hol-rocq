#!/usr/bin/env python3
"""Check that actual visited-memo operations only alter HS and control73/74."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
from front_parameter_frame_checker import children
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);bodies={n:b for n,_,_,b in functions};selected={'hs_clear','hs_find','hs_put'};pending=list(selected)
 while pending:
  for name in children(bodies[pending.pop()]):
   if name not in selected:selected.add(name);pending.append(name)
 names=';'.join('"'+name+'"'for name in sorted(selected))
 text=f'''From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import AguaL AguaLHoistSeenOnly AguaLHoistSeenEffects AguaCheckerSourceProgram.
Import ListNotations AguaL AguaLHoistSeenOnly AguaLHoistSeenEffects.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerSeenOnlyNames:=[{names}].
Definition checkerSeenOnlyCalls name:=existsb(String.eqb name)checkerSeenOnlyNames.
Theorem checker_seen_only_safe:seenProgramSafeb checkerSeenOnlyCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_seen_only_frame name fuel args s values final:
 In name checkerSeenOnlyNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 locals final=locals s/\\SeenOnly(heap s)(heap final).
Proof.
 intros Member Run;apply(seen_invoke_frame checkerSeenOnlyCalls AguaCheckerSourceProgram name fuel args s values final).
 - apply seen_program_closed;exact checker_seen_only_safe.
 - unfold checkerSeenOnlyCalls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl].
 - exact Run.
Qed.
'''
 for name in sorted(selected):
  text+=f'''Theorem checker_seen_only_{name}_member:In "{name}" checkerSeenOnlyNames.
Proof. vm_compute;tauto. Qed.
'''
 text+='Print Assumptions checker_seen_only_frame.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistSeenOnly.v').write_text(text)
 print('Generated exact visited-memo-only footprint for',len(selected),'original functions.')
if __name__=='__main__':main()
