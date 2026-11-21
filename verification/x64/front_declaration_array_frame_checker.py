#!/usr/bin/env python3
"""Check every actual non-declaration frontend callee preserves both declaration arrays."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
from front_parameter_frame_checker import children
ROOTS=['front_init','apply_rec','apply_expr','line_rec']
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
 text=f'''(** The original source bodies, not generator assertions, establish the
    transitive preservation of declaration rows and parameter vectors. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import AguaL AguaLProtectedArray AguaLFrontInitialParams
 AguaLFrontParamPutRoom AguaCheckerSourceProgram.
Import ListNotations AguaL AguaLProtectedArray AguaLFrontInitialParams AguaLFrontParamPutRoom.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerDeclarationFrameNames:=[{names}].
Definition checkerDeclarationFrameCalls name:=existsb(String.eqb name)checkerDeclarationFrameNames.
Theorem checker_declaration_rows_program_safe:
 arrayProgramSafeb 67 checkerDeclarationFrameCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_declaration_params_program_safe:
 arrayProgramSafeb 68 checkerDeclarationFrameCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_declaration_arrays_frame name fuel args s returned final:
 In name checkerDeclarationFrameNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(returned,final)->
 words(heap final)(tier0 67)=words(heap s)(tier0 67)/\\
 words(heap final)(tier0 68)=words(heap s)(tier0 68).
Proof.
 intros Member Run.
 assert(Allowed:checkerDeclarationFrameCalls name=true).
 {{ unfold checkerDeclarationFrameCalls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl]. }}
 split.
 - exact(call_array_preserved 67 checkerDeclarationFrameCalls AguaCheckerSourceProgram fuel name args s returned final
   (array_program_closed 67 checkerDeclarationFrameCalls AguaCheckerSourceProgram checker_declaration_rows_program_safe)Allowed Run(tier0 67)eq_refl).
 - exact(call_array_preserved 68 checkerDeclarationFrameCalls AguaCheckerSourceProgram fuel name args s returned final
   (array_program_closed 68 checkerDeclarationFrameCalls AguaCheckerSourceProgram checker_declaration_params_program_safe)Allowed Run(tier0 68)eq_refl).
Qed.
Theorem checker_declaration_ready_frame name fuel args s returned final:
 In name checkerDeclarationFrameNames->ParamReady(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(returned,final)->ParamReady(heap final).
Proof.
 intros Member Ready Run;exact(param_ready_array(heap s)(heap final)
 (proj2(checker_declaration_arrays_frame name fuel args s returned final Member Run))Ready).
Qed.
'''
 for name in ROOTS:
  text+=f'''Theorem checker_declaration_{name}_frame_member:In "{name}" checkerDeclarationFrameNames.
Proof. vm_compute;tauto. Qed.
'''
 text+='Print Assumptions checker_declaration_arrays_frame.\nPrint Assumptions checker_declaration_ready_frame.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclarationArrayFrame.v').write_text(text)
 print(f'Generated declaration-array preservation for {len(selected)} actual source functions.')
if __name__=='__main__':main()
