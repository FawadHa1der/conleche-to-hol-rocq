#!/usr/bin/env python3
"""Check the complete original frontend preserves the actual builtin prelude count cell."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLProtectedControlCell AguaCheckerSourceProgram AguaCheckerFrontControlFlag.
Import ListNotations X64Words AguaL AguaLArenaMemory.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_front_prelude_count_safe:
 AguaLProtectedControlCell.controlProgramSafeb(W 240)checkerFrontControlCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_front_prelude_count name fuel args s values final:
 In name checkerFrontControlNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 readWord(heap final)(tier0 1)(W 240)=readWord(heap s)(tier0 1)(W 240).
Proof.
 intros Member Run;assert(Allowed:checkerFrontControlCalls name=true).
 { unfold checkerFrontControlCalls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl]. }
 exact(AguaLProtectedControlCell.call_control_preserved(W 240)checkerFrontControlCalls AguaCheckerSourceProgram fuel name args s values final
 (AguaLProtectedControlCell.control_program_closed(W 240)checkerFrontControlCalls AguaCheckerSourceProgram checker_front_prelude_count_safe)Allowed Run).
Qed.
Print Assumptions checker_front_prelude_count.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontPreludeCount.v').write_text(TEXT)
 print('Generated exact original frontend protection of prelude count240.')
if __name__=='__main__':main()
