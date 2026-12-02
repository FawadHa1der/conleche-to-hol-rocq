#!/usr/bin/env python3
"""Derive protected hoist memo/pin frames from literal frontend call closures."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
from front_parameter_frame_checker import children

def generate(functions,roots,prefix,module,pins):
 bodies={n:b for n,_,_,b in functions};selected=set(roots);pending=list(roots)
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
Definition {prefix}Names:=[{names}].
Definition {prefix}Calls name:=existsb(String.eqb name){prefix}Names.
'''
 for slot in [75,76]+([128]if pins else[]):
  text+=f'''Theorem {prefix}_array{slot}_safe:arrayProgramSafeb {slot} {prefix}Calls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
'''
 for slot in [73,75]:
  text+=f'''Theorem {prefix}_control{slot}_safe:AguaLProtectedControlCell.controlProgramSafeb(W {slot}){prefix}Calls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
'''
 text+='Local Opaque AguaCheckerSourceProgram exec invoke.\n'
 conclusion='AguaLPrepareHoistFrame.Frame(heap s)(heap final)'if pins else'MemoFrame(MemoSchema 75(W 73))(heap s)(heap final)/\\MemoFrame(MemoSchema 76(W 75))(heap s)(heap final)'
 text+=f'''Theorem {prefix}_frame name fuel args s values final:
 In name {prefix}Names->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 {conclusion}.
Proof.
 intros Member Run;assert(Allowed:{prefix}Calls name=true).
 {{ unfold {prefix}Calls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl]. }}
 assert(Size:List.length(words(heap final)(tier0 1))=List.length(words(heap s)(tier0 1))).
 {{ exact(proj2(proj2(@invoke_sizes AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args values s final(fsound_exec AguaCheckerSourceProgram fuel)Run))(tier0 1)). }}
 constructor.
'''
 for array,control in [(75,73),(76,75)]:
  text+=f''' - split.
   + exact(call_array_preserved {array} {prefix}Calls AguaCheckerSourceProgram fuel name args s values final
      (array_program_closed {array} {prefix}Calls AguaCheckerSourceProgram {prefix}_array{array}_safe)Allowed Run(tier0 {array})eq_refl).
   + split;[|exact Size].
     exact(AguaLProtectedControlCell.call_control_preserved(W {control}){prefix}Calls AguaCheckerSourceProgram fuel name args s values final
      (AguaLProtectedControlCell.control_program_closed(W {control}){prefix}Calls AguaCheckerSourceProgram {prefix}_control{control}_safe)Allowed Run).
'''
 if pins:
  text+=f''' - exact(call_array_preserved 128 {prefix}Calls AguaCheckerSourceProgram fuel name args s values final
    (array_program_closed 128 {prefix}Calls AguaCheckerSourceProgram {prefix}_array128_safe)Allowed Run(tier0 128)eq_refl).
'''
 text+='Qed.\n'
 for name in roots:
  text+=f'''Theorem {prefix}_{name}_member:In "{name}" {prefix}Names.
Proof. vm_compute;tauto. Qed.
'''
 text+=f'Print Assumptions {prefix}_frame.\n'
 return text,len(selected)

def marker(functions):
 bodies={n:b for n,_,_,b in functions};selected={'front_run'};pending=['front_run']
 while pending:
  for n in children(bodies[pending.pop()]):
   if n not in selected:selected.add(n);pending.append(n)
 names=';'.join('"'+n+'"'for n in sorted(selected))
 return f'''From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLProtectedControlCell AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerFrontendMarkerNames:=[{names}].
Definition checkerFrontendMarkerCalls name:=existsb(String.eqb name)checkerFrontendMarkerNames.
Theorem checker_frontend_marker_safe:AguaLProtectedControlCell.controlProgramSafeb(W 240)checkerFrontendMarkerCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_frontend_marker_allowed:checkerFrontendMarkerCalls "front_run"=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_frontend_marker fuel s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_run"[]s=Ok(values,final)->
 readWord(heap final)(tier0 1)(W 240)=readWord(heap s)(tier0 1)(W 240).
Proof.
 intro Run;exact(AguaLProtectedControlCell.call_control_preserved(W 240)checkerFrontendMarkerCalls AguaCheckerSourceProgram fuel
  "front_run"[]s values final(AguaLProtectedControlCell.control_program_closed(W 240)checkerFrontendMarkerCalls
   AguaCheckerSourceProgram checker_frontend_marker_safe)checker_frontend_marker_allowed Run).
Qed.
Print Assumptions checker_frontend_marker.
'''

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);a.output.mkdir(parents=True,exist_ok=True)
 for roots,prefix,module,pins in [(['intern_reserved_pins'],'checkerReservedHoistMemo','AguaCheckerReservedHoistMemoFrame',False),(['builtin_prelude','front_run'],'checkerFrontendHoist','AguaCheckerFrontendHoistFrame',True)]:
  text,n=generate(functions,roots,prefix,module,pins);(a.output/(module+'.v')).write_text(text)
  print('Generated',module,'from',n,'literal functions; not compiled.')
 (a.output/'AguaCheckerFrontendPreludeMarker.v').write_text(marker(functions))
if __name__=='__main__':main()
