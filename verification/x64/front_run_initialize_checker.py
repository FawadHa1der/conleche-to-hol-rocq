#!/usr/bin/env python3
"""Extract complete physical initialization from actual pinned front_run calls."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from embed_checker import read_program
TEXT=r'''(** The actual complete front_run invocation supplies its real
    initializer execution. Physical starting invariants and initial source
    tables are derived before its original line loop begins. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLFrontNameTable AguaLFrontLevelTable
 AguaLFrontRunCode AguaLFrontRunInitialization AguaCheckerSourceProgram AguaCheckerSourcePart@PART@
 AguaCheckerTable AguaCheckerCapacityStage AguaCheckerFrontInitializedPool.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLFrontNameTable AguaLFrontLevelTable
 AguaLFrontRunCode AguaLFrontRunInitialization.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_front_run_definition:AguaCheckerSourceFn@INDEX@=exactFrontRun "front_init" "front_line".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_front_run_lookup:lookup AguaCheckerSourceProgram "front_run"=Some(exactFrontRun "front_init" "front_line").
Proof. rewrite <-checker_front_run_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram checkerTable checkerCapacitySlots exec invoke.
Theorem checker_front_run_initialized input pins mode modeValue saved fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode modeValue)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_run"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)saved)=Ok(returned,final)->
 exists k ready signal last names levels nameValue levelValue,
 fuel=Datatypes.S k/\locals ready=localsInit[]/\AguaL.bytes(heap ready)243=input/\PoolOK(heap ready)/\NamePoolBounded(heap ready)/\
 NameLevelState names levels(heap ready)/\FrontNameTable(heap ready)[(0%nat,nameValue)](st_names StateD_init)/\
 FrontLevelTable levels(heap ready)[(0%nat,levelValue)](st_levels StateD_init)/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)(frontRunTail "front_line")(setLocs ready[1%nat][W 0])=Ok(signal,last)/\
 returned=retVal signal/\final=State(heap last)saved.
Proof.
 intros Caps Run.
 destruct(front_run_memory_initialization AguaCheckerSourceProgram fuel "front_run" "front_init" "front_line"
 (presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)saved returned final checker_front_run_lookup Run)
 as[k[initValues[ready[signal[last[Fuel[Init[Tail[Return Final]]]]]]]]].
 destruct(checker_front_initialized input pins mode modeValue(localsInit[])k initValues ready Caps Init)
 as[InitValues[Locals[Input[Pool[Bounded[names[levels[nameValue[levelValue[State[Names Levels]]]]]]]]]]].
 subst initValues;exists k,ready,signal,last,names,levels,nameValue,levelValue.
 split;[exact Fuel|];split;[exact Locals|];split;[exact Input|];split;[exact Pool|];split;[exact Bounded|];
 split;[exact State|];split;[exact Names|];split;[exact Levels|];split;[exact Tail|];split;assumption.
Qed.
Print Assumptions checker_front_run_initialized.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);i=next(i for i,f in enumerate(functions)if f[0]=='front_run')
 a.output.mkdir(parents=True,exist_ok=True)
 (a.output/'AguaCheckerFrontRunInitialized.v').write_text(TEXT.replace('@PART@',f'{i//32:03d}').replace('@INDEX@',f'{i:04d}'))
 print('Generated exact front_run initialization and initial physical source tables.')
if __name__=='__main__':main()
