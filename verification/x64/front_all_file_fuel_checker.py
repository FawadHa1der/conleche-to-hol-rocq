#!/usr/bin/env python3
"""Remove the frontend proof-budget premise using proved successful-call fuel monotonicity."""
import argparse
from pathlib import Path
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaExprGraph AguaLFrontInitialLiteralGraph AguaLArenaUniverseListGraph AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontAllFileRecord AguaLFrontAllFileInput AguaLFrontAllFileParse AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLArenaMemory AguaLFrontInductiveWorkCode
 AguaLFrontRunCode AguaLFrontRunInitialization AguaCheckerTable AguaCheckerCapacityStage AguaCheckerFrontRunInitialized
 AguaCheckerFrontInitializedTenSource AguaCheckerFrontInitializedParams AguaCheckerFrontInitializedDeclarationArena
 AguaCheckerFrontInitializedScratch AguaCheckerFrontInitializedWorkSmall AguaCheckerFrontAllFileRunTail AguaCheckerFrontAllFileRun AguaLFuel AguaCheckerFrontBasicLoopBudget AguaCheckerByteFrame.
Import AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables AguaLArenaExprGraph AguaLFrontInitialLiteralGraph
 AguaLArenaUniverseListGraph AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontAllFileRecord AguaLFrontAllFileInput
 AguaLFrontAllFileParse AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLArenaMemory AguaLFrontInductiveWorkCode AguaLFrontRunCode AguaLFrontRunInitialization.
Local Opaque checkerTable checkerCapacitySlots U W add.
Theorem checker_front_run_all_file_any_fuel parseFuel input pins mode modeValue saved records fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode modeValue)->
 Z.of_nat(List.length input)+4<wordModulus->
 scanAllFileInput parseFuel(map(fun b=>Z.to_nat(UB b))input)0=Some records->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_run"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)saved)=Ok(returned,final)->
 returned=[W 0]/\locals final=saved/\exists names levels lists graph persistent scratch handles nameHandles levelHandles raw rich,
 applyAllFileLines StateD_init records=inr rich/\Utf8State raw rich/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)(st_decls raw)/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\AguaL.bytes(heap final)243=input.
Proof.
 intros Caps Size Parsed Run.
 set(budget:=Nat.max fuel(checkerLineRecBudget(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)+List.length records+4)).
 assert(Lift:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram budget)"front_run"[]
   (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)saved)=Ok(returned,final)).
 { apply(@AguaLFuel.invoke_extends AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(exec AguaCheckerSourceProgram budget)).
   - intros command state result Success;exact(@AguaLFuel.exec_success_more AguaCheckerSourceProgram fuel budget command state result
     ltac:(unfold budget;apply Nat.le_max_l)Success).
   - exact Run. }
 exact(checker_front_run_all_file_checked parseFuel input pins mode modeValue saved records budget returned final
 Caps Size Parsed ltac:(unfold budget;apply Nat.le_max_r)Lift).
Qed.
Print Assumptions checker_front_run_all_file_any_fuel.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontAllFileFuel.v').write_text(HEADER+TEXT)
 print('Generated actual whole frontend result with no supplied interpreter fuel lower bound.')
if __name__=='__main__':main()
