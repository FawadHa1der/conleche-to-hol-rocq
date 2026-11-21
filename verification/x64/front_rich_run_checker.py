#!/usr/bin/env python3
"""Compose the actual initialized frontend with the full ExportC Unicode interpretation."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLFrontFileInput AguaLFrontFileParse AguaLFrontTenSourceState AguaLFrontFileRecord AguaLFrontUtf8State AguaLFrontRichFile
 AguaCheckerTable AguaCheckerCapacityStage AguaCheckerFrontFileRun.
Import AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables AguaLFrontFileInput AguaLFrontFileParse
 AguaLFrontTenSourceState AguaLFrontFileRecord AguaLFrontUtf8State AguaLFrontRichFile.
Local Opaque checkerTable checkerCapacitySlots U W add.
Theorem checker_front_run_rich_source input pins mode modeValue saved records fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode modeValue)->
 Z.of_nat(List.length input)+4<wordModulus->
 FileInputLines(map(fun b=>Z.to_nat(UB b))input)0 records->
 (checkerLineRecBudget(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)+List.length records+2<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_run"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)saved)=Ok(returned,final)->
 returned=[W 0] /\locals final=saved /\exists names levels lists graph persistent scratch handles nameHandles levelHandles raw rich,
 applyRichFileLines StateD_init records=inr rich /\Utf8State raw rich /\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw /\
 AguaL.bytes(heap final)243=input.
Proof.
 intros Caps Size Parsed Enough Run.
 destruct(checker_front_run_file_source input pins mode modeValue saved records fuel returned final Caps Size Parsed Enough Run)
 as(Returned & Locals & names & levels & lists & graph & persistent & scratch & handles & nameHandles & levelHandles & raw & Fold & Arena & Input).
 destruct(file_fold_rich records(file_input_utf8 _ _ _ Parsed)StateD_init StateD_init raw utf8_state_init Fold)as[rich[RichFold Related]].
 split;[exact Returned|split;[exact Locals|]].
 exists names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,raw,rich.
 exact(conj RichFold(conj Related(conj Arena Input))).
Qed.
Theorem checker_front_run_rich_checked parseFuel input pins mode modeValue saved records fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode modeValue)->
 Z.of_nat(List.length input)+4<wordModulus->
 scanFileInput parseFuel(map(fun b=>Z.to_nat(UB b))input)0=Some records->
 (checkerLineRecBudget(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)+List.length records+2<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_run"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)saved)=Ok(returned,final)->
 returned=[W 0] /\locals final=saved /\exists names levels lists graph persistent scratch handles nameHandles levelHandles raw rich,
 applyRichFileLines StateD_init records=inr rich /\Utf8State raw rich /\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw /\
 AguaL.bytes(heap final)243=input.
Proof.
 intros Caps Size Parsed Enough Run;exact(checker_front_run_rich_source input pins mode modeValue saved records fuel returned final
 Caps Size(scan_file_input_sound parseFuel(map(fun b=>Z.to_nat(UB b))input)0 records Parsed)Enough Run).
Qed.
Print Assumptions checker_front_run_rich_source.
Print Assumptions checker_front_run_rich_checked.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontRichRun.v').write_text(HEADER+TEXT)
 print('Generated actual initialized frontend to full ExportC UTF-8 interpretation.')
if __name__=='__main__':main()
