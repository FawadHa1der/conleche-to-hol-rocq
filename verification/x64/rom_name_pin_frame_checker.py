#!/usr/bin/env python3
"""Check the exact ROM-name call closure never writes the reserved pin vector."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
from front_parameter_frame_checker import children

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);bodies={n:b for n,_,_,b in functions};selected={'rom_name'};pending=list(selected)
 while pending:
  for n in children(bodies[pending.pop()]):
   if n not in selected:selected.add(n);pending.append(n)
 names=';'.join('"'+n+'"'for n in sorted(selected))
 text=f'''From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLProtectedArray AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLProtectedArray.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerRomNameNames:=[{names}].
Definition checkerRomNameCalls name:=existsb(String.eqb name)checkerRomNameNames.
Theorem checker_rom_name_pins_safe:arrayProgramSafeb 128 checkerRomNameCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_rom_name_allowed:checkerRomNameCalls "rom_name"=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_rom_name_pin_frame fuel args s returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rom_name" args s=Ok(returned,final)->
 words(heap final)(tier0 128)=words(heap s)(tier0 128).
Proof.
 intro Run;exact(call_array_preserved 128 checkerRomNameCalls AguaCheckerSourceProgram fuel "rom_name" args s returned final
 (array_program_closed 128 checkerRomNameCalls AguaCheckerSourceProgram checker_rom_name_pins_safe)
 checker_rom_name_allowed Run(tier0 128)eq_refl).
Qed.
Print Assumptions checker_rom_name_pin_frame.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerRomNamePinFrame.v').write_text(text)
 print('Generated exact read-only pin frame for',len(selected),'ROM-name callees.')
if __name__=='__main__':main()
