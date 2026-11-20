#!/usr/bin/env python3
"""Extract expression and sort initialization from the actual pinned front_run call."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from embed_checker import read_program
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaExprGraph AguaLArenaSortStoreFrames AguaLFrontExprReady AguaLFrontRunCode AguaLFrontRunInitialization
 AguaCheckerSourceProgram AguaCheckerTable AguaCheckerCapacityStage AguaCheckerFrontRunInitialized
 AguaCheckerFrontInitializedPool AguaCheckerFrontInitializedExpr AguaCheckerFrontInitializedSort.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaExprGraph AguaLArenaSortStoreFrames AguaLFrontExprReady AguaLFrontRunCode AguaLFrontRunInitialization.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram checkerTable checkerCapacitySlots exec invoke.
Theorem checker_front_run_sort_initialized input pins mode modeValue saved fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode modeValue)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_run"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)saved)=Ok(returned,final)->
 exists k ready signal last,
 fuel=Datatypes.S k /\ locals ready=localsInit[] /\ AguaL.bytes(heap ready)243=input /\
 ExprReady emptyExprGraph[](heap ready) /\ SortStore emptyExprGraph(heap ready) /\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)(frontRunTail "front_line")(setLocs ready[1%nat][W 0])=Ok(signal,last) /\
 returned=retVal signal /\ final=State(heap last)saved.
Proof.
 intros Caps Run.
 destruct(front_run_memory_initialization AguaCheckerSourceProgram fuel "front_run" "front_init" "front_line"
 (presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)saved returned final checker_front_run_lookup Run)
 as[k[initValues[ready[signal[last[Fuel[Init[Tail[Return Final]]]]]]]]].
 destruct(checker_front_initialized_expr input pins mode modeValue(localsInit[])k initValues ready Caps Init)
 as[InitValues[Locals Ready]].
 destruct(checker_front_initialized input pins mode modeValue(localsInit[])k initValues ready Caps Init)
 as[_[_[Input Rest]]].
 destruct(checker_front_initialized_sort input pins mode modeValue(localsInit[])k initValues ready Caps Init)as[_[_ Sort]].
 subst initValues;exists k,ready,signal,last.
 split;[exact Fuel|];split;[exact Locals|];split;[exact Input|];split;[exact Ready|];split;[exact Sort|];split;[exact Tail|];split;assumption.
Qed.
Print Assumptions checker_front_run_sort_initialized.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);i=next(i for i,f in enumerate(functions)if f[0]=='front_run')
 a.output.mkdir(parents=True,exist_ok=True)
 (a.output/'AguaCheckerFrontRunSortInitialized.v').write_text(TEXT.replace('@PART@',f'{i//32:03d}').replace('@INDEX@',f'{i:04d}'))
 print('Generated actual front_run-derived expression and sort initialization without supplied child execution.')
if __name__=='__main__':main()
