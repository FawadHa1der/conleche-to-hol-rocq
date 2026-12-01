#!/usr/bin/env python3
"""Check complete original reserved-pin call closure preserves frontend control and row arrays."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
from front_parameter_frame_checker import children

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);bodies={n:b for n,_,_,b in functions};selected={'intern_reserved_pins'};pending=list(selected)
 while pending:
  for n in children(bodies[pending.pop()]):
   if n not in selected:selected.add(n);pending.append(n)
 names=';'.join('"'+n+'"'for n in sorted(selected))
 text=f'''From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLProtectedArray AguaLFrontControlCell
 AguaLFrontInitialParams AguaLFrontParamPutRoom AguaLFrontWorkSmallCalls AguaLFrontInductiveWorkCode AguaCheckerSourceProgram AguaCheckerByteFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLProtectedArray AguaLFrontControlCell
 AguaLFrontInitialParams AguaLFrontParamPutRoom AguaLFrontWorkSmallCalls AguaLFrontInductiveWorkCode.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerReservedNames:=[{names}].
Definition checkerReservedCalls name:=existsb(String.eqb name)checkerReservedNames.
Theorem checker_reserved_rows_safe:arrayProgramSafeb 67 checkerReservedCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_reserved_params_safe:arrayProgramSafeb 68 checkerReservedCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_reserved_flag_safe:controlProgramSafeb checkerReservedCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_reserved_frame name fuel args s returned final:
 In name checkerReservedNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(returned,final)->
 words(heap final)(tier0 67)=words(heap s)(tier0 67)/\\words(heap final)(tier0 68)=words(heap s)(tier0 68)/\\
 readWord(heap final)(tier0 1)(W 1)=readWord(heap s)(tier0 1)(W 1)/\\
 (forall array,bytes(heap final)array=bytes(heap s)array).
Proof.
 intros Member Run;assert(Allowed:checkerReservedCalls name=true).
 {{ unfold checkerReservedCalls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl]. }}
 split.
 - exact(call_array_preserved 67 checkerReservedCalls AguaCheckerSourceProgram fuel name args s returned final
 (array_program_closed 67 checkerReservedCalls AguaCheckerSourceProgram checker_reserved_rows_safe)Allowed Run(tier0 67)eq_refl).
 - split.
   + exact(call_array_preserved 68 checkerReservedCalls AguaCheckerSourceProgram fuel name args s returned final
 (array_program_closed 68 checkerReservedCalls AguaCheckerSourceProgram checker_reserved_params_safe)Allowed Run(tier0 68)eq_refl).
   + split.
     * exact(call_control_preserved checkerReservedCalls AguaCheckerSourceProgram fuel name args s returned final
 (control_program_closed checkerReservedCalls AguaCheckerSourceProgram checker_reserved_flag_safe)Allowed Run).
     * intro array;exact(@checker_source_byte_frame fuel name args s returned final Run array).
Qed.
Theorem checker_reserved_resources name fuel args s returned final:
 In name checkerReservedNames->ParamReady(heap s)->WorkSmall(heap s)70->WorkSmall(heap s)71->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(returned,final)->
 ParamReady(heap final)/\\WorkSmall(heap final)70/\\WorkSmall(heap final)71.
Proof.
 intros Member Ready Small70 Small71 Run.
 destruct(checker_reserved_frame name fuel args s returned final Member Run)as[Rows[Params Rest]].
 split;[exact(param_ready_array _ _ Params Ready)|split;eapply work_small_call;eassumption].
Qed.
'''
 for name in ['intern_reserved_pins','rom_names_to','rom_name','rom_put','rom_u64','intern_nanon','intern_nnum','intern_nstr','intern_ls','intern_zero','intern_succ','intern_sort']:
  text+=f'''Theorem checker_reserved_{name}_member:In "{name}" checkerReservedNames.
Proof. vm_compute;tauto. Qed.
'''
 text+='Print Assumptions checker_reserved_frame.\nPrint Assumptions checker_reserved_resources.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedFrontendFrames.v').write_text(text)
 print('Generated checked reserved-pin resource closure for',len(selected),'original source functions.')
if __name__=='__main__':main()
