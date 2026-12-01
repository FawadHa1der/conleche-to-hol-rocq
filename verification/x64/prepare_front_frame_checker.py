#!/usr/bin/env python3
"""Check exact preparation lookup closure preserves source rows, vectors and workspace ownership."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
from front_parameter_frame_checker import children

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);bodies={n:b for n,_,_,b in functions};selected={'prep_front'};pending=list(selected)
 while pending:
  for n in children(bodies[pending.pop()]):
   if n not in selected:selected.add(n);pending.append(n)
 names=';'.join('"'+n+'"'for n in sorted(selected))
 text=f'''From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLProtectedArray AguaLProtectedControlCell AguaCheckerSourceProgram AguaCheckerByteFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLProtectedArray.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerPrepareFrontNames:=[{names}].
Definition checkerPrepareFrontCalls name:=existsb(String.eqb name)checkerPrepareFrontNames.
Theorem checker_prepare_front_rows_safe:arrayProgramSafeb 67 checkerPrepareFrontCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_prepare_front_params_safe:arrayProgramSafeb 68 checkerPrepareFrontCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_prepare_front_flag_safe:AguaLProtectedControlCell.controlProgramSafeb(W 1)checkerPrepareFrontCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_prepare_front_frontier_safe:AguaLProtectedControlCell.controlProgramSafeb(W 200)checkerPrepareFrontCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_prepare_front_frame name fuel args s values final:
 In name checkerPrepareFrontNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 words(heap final)(tier0 67)=words(heap s)(tier0 67)/\\words(heap final)(tier0 68)=words(heap s)(tier0 68)/\\
 readWord(heap final)(tier0 1)(W 1)=readWord(heap s)(tier0 1)(W 1)/\\
 readWord(heap final)(tier0 1)(W 200)=readWord(heap s)(tier0 1)(W 200)/\\
 (forall a,bytes(heap final)a=bytes(heap s)a).
Proof.
 intros Member Run;assert(Allowed:checkerPrepareFrontCalls name=true).
 {{ unfold checkerPrepareFrontCalls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl]. }}
 split.
 - exact(call_array_preserved 67 checkerPrepareFrontCalls AguaCheckerSourceProgram fuel name args s values final
   (array_program_closed 67 checkerPrepareFrontCalls AguaCheckerSourceProgram checker_prepare_front_rows_safe)Allowed Run(tier0 67)eq_refl).
 - split.
   + exact(call_array_preserved 68 checkerPrepareFrontCalls AguaCheckerSourceProgram fuel name args s values final
     (array_program_closed 68 checkerPrepareFrontCalls AguaCheckerSourceProgram checker_prepare_front_params_safe)Allowed Run(tier0 68)eq_refl).
   + split.
     * exact(AguaLProtectedControlCell.call_control_preserved(W 1)checkerPrepareFrontCalls AguaCheckerSourceProgram fuel name args s values final
       (AguaLProtectedControlCell.control_program_closed(W 1)checkerPrepareFrontCalls AguaCheckerSourceProgram checker_prepare_front_flag_safe)Allowed Run).
     * split.
       -- exact(AguaLProtectedControlCell.call_control_preserved(W 200)checkerPrepareFrontCalls AguaCheckerSourceProgram fuel name args s values final
         (AguaLProtectedControlCell.control_program_closed(W 200)checkerPrepareFrontCalls AguaCheckerSourceProgram checker_prepare_front_frontier_safe)Allowed Run).
       -- intro a;exact(@checker_source_byte_frame fuel name args s values final Run a).
Qed.
'''
 for name in ['prep_front','decl_key','decl_declares','decl_declares_go','prep_find','intern_nanon']:
  text+=f'''Theorem checker_prepare_front_{name}_member:In "{name}" checkerPrepareFrontNames.
Proof. vm_compute;tauto. Qed.
'''
 text+='Print Assumptions checker_prepare_front_frame.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepareFrontFrame.v').write_text(text)
 print('Generated exact lookup closure frame for',len(selected),'original functions.')
if __name__=='__main__':main()
