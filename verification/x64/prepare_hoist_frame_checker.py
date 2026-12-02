#!/usr/bin/env python3
"""Check the literal preparation prefix's preservation of hoist memos and pins."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
from front_parameter_frame_checker import children

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);bodies={n:b for n,_,_,b in functions}
 roots=['prep_front','prep_rest','iw_alloc','hoist_zero'];selected=set(roots);pending=list(roots)
 while pending:
  for n in children(bodies[pending.pop()]):
   if n not in selected:selected.add(n);pending.append(n)
 names=';'.join('"'+n+'"'for n in sorted(selected))
 text=f'''From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLProtectedArray AguaLProtectedControlCell
 AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLArenaMemoLayout AguaLArenaProtectedMemos AguaLPrepareHoistFrame AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLProtectedArray AguaLBceFacts AguaLBcePostContract AguaLBcePost
 AguaLArenaMemoLayout AguaLArenaProtectedMemos.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerPrepareHoistFrameNames:=[{names}].
Definition checkerPrepareHoistFrameCalls name:=existsb(String.eqb name)checkerPrepareHoistFrameNames.
'''
 for slot in [75,76,128]:
  text+=f'''Theorem checker_prepare_hoist_array{slot}_safe:arrayProgramSafeb {slot} checkerPrepareHoistFrameCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
'''
 for slot in [73,75]:
  text+=f'''Theorem checker_prepare_hoist_control{slot}_safe:AguaLProtectedControlCell.controlProgramSafeb(W {slot})checkerPrepareHoistFrameCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
'''
 text+='Local Opaque AguaCheckerSourceProgram exec invoke.\n'
 text+=r'''Theorem checker_prepare_hoist_frame name fuel args s values final:
 In name checkerPrepareHoistFrameNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 AguaLPrepareHoistFrame.Frame(heap s)(heap final).
Proof.
 intros Member Run;assert(Allowed:checkerPrepareHoistFrameCalls name=true).
 { unfold checkerPrepareHoistFrameCalls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl]. }
 assert(Size:List.length(words(heap final)(tier0 1))=List.length(words(heap s)(tier0 1))).
 { exact(proj2(proj2(@invoke_sizes AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args values s final(fsound_exec AguaCheckerSourceProgram fuel)Run))(tier0 1)). }
 constructor.
'''
 for array,control in [(75,73),(76,75)]:
  text+=f''' - split.
   + exact(call_array_preserved {array} checkerPrepareHoistFrameCalls AguaCheckerSourceProgram fuel name args s values final
     (array_program_closed {array} checkerPrepareHoistFrameCalls AguaCheckerSourceProgram checker_prepare_hoist_array{array}_safe)Allowed Run(tier0 {array})eq_refl).
   + split;[|exact Size].
     exact(AguaLProtectedControlCell.call_control_preserved(W {control})checkerPrepareHoistFrameCalls AguaCheckerSourceProgram fuel name args s values final
      (AguaLProtectedControlCell.control_program_closed(W {control})checkerPrepareHoistFrameCalls AguaCheckerSourceProgram checker_prepare_hoist_control{control}_safe)Allowed Run).
'''
 text+=''' - exact(call_array_preserved 128 checkerPrepareHoistFrameCalls AguaCheckerSourceProgram fuel name args s values final
   (array_program_closed 128 checkerPrepareHoistFrameCalls AguaCheckerSourceProgram checker_prepare_hoist_array128_safe)Allowed Run(tier0 128)eq_refl).
Qed.
'''
 for name in roots:
  text+=f'''Theorem checker_prepare_hoist_{name}_member:In "{name}" checkerPrepareHoistFrameNames.
Proof. vm_compute;tauto. Qed.
'''
 text+='Print Assumptions checker_prepare_hoist_frame.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepareHoistFrame.v').write_text(text)
 print('Generated preserved hoist state for',len(selected),'literal preparation-prefix functions; not compiled.')
if __name__=='__main__':main()
