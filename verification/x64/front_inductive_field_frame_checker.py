#!/usr/bin/env python3
"""Kernel-check the exact original inductive field parser's transitive scratch-only write footprint."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
from front_parameter_frame_checker import children
ROOTS=['ind_fields']
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);bodies={name:body for name,_,_,body in functions}
 selected,pending=set(ROOTS),list(ROOTS)
 while pending:
  for name in children(bodies[pending.pop()]):
   if name not in selected:selected.add(name);pending.append(name)
 names=';'.join('"'+name+'"'for name in sorted(selected))
 text=f'''(** All footprint facts are checked on the original source bodies. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLWordStoreFrame AguaLWordStoreCalls
 AguaLFrontInductiveScratchFrame AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLWordStoreFrame AguaLWordStoreCalls AguaLFrontInductiveScratchFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition checkerInductiveFieldNames:=[{names}].
Definition checkerInductiveFieldCalls name:=existsb(String.eqb name)checkerInductiveFieldNames.
Theorem checker_inductive_field_program_safe:
 wordStoreProgramb [70;71]%nat checkerInductiveFieldCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_inductive_field_frame name fuel args s returned final:
 In name checkerInductiveFieldNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(returned,final)->
 InductiveScratchFrame(heap s)(heap final).
Proof.
 intros Member Run.
 assert(Allowed:checkerInductiveFieldCalls name=true).
 {{ unfold checkerInductiveFieldCalls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl]. }}
 exact(word_store_call [70;71]%nat checkerInductiveFieldCalls AguaCheckerSourceProgram fuel name args s returned final
 (word_store_program_closed [70;71]%nat checkerInductiveFieldCalls AguaCheckerSourceProgram checker_inductive_field_program_safe)Allowed Run).
Qed.
Theorem checker_inductive_field_root_member:In "ind_fields" checkerInductiveFieldNames.
Proof. vm_compute;tauto. Qed.
Print Assumptions checker_inductive_field_frame.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveFieldFrame.v').write_text(text)
 print(f'Generated exact scratch-only frame for {len(selected)} original inductive field functions.')
if __name__=='__main__':main()
