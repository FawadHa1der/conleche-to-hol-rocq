#!/usr/bin/env python3
"""Derive original user input parsing after actual loaded builtin initialization."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from frontend_preparation_resources_checker import TEXT as PRIOR
HEADER=PRIOR[:PRIOR.index('Theorem checker_loaded_frontend_prepare_resources')]
TEXT=r'''
From ConLeche Require Import AguaCheckerBuiltinPreludeSourceViews AguaCheckerFrontRetainedAcceptedInput.
Theorem checker_loaded_frontend_accepted_input input pins mode value reservedFuel preludeFuel userFuel
 s reservedValues reserved preludeValues ready final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 heap s=presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30->
 pins=List.app checkerPinROM(skipn(List.length checkerPinROM)pins)->Z.of_nat(List.length input)+4<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram reservedFuel)"intern_reserved_pins"[]s=Ok(reservedValues,reserved)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram preludeFuel)"builtin_prelude"[]reserved=Ok(preludeValues,ready)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram userFuel)"front_run"[]ready=Ok([W 0],final)->
 exists records,AllFileInputLines(map(fun b=>Z.to_nat(UB b))input)0 records.
Proof.
 intros Caps Heap PinPrefix Size Reserved Prelude User.
 destruct(checker_reserved_loaded_frontend_pins input pins mode value reservedFuel s reservedValues reserved Caps Heap PinPrefix Reserved)
 as(ReservedValues & rnames & rlevels & rlists & rgraph & RState & RParams & RArena & RFlag & RSmall70 & RSmall71 & RInput & RPins & PrimaryPins).
 destruct(checker_builtin_prelude_source_views rnames rlevels rlists rgraph emptyLiteralRaw emptyLiteralRaw preludeFuel reserved preludeValues ready
 RState RParams RArena RFlag RSmall70 RSmall71 Prelude)
 as(PreludeValues & PreludeLocals & pnames & plevels & plists & pgraph & ppersistent & pscratch & praw & PUtf8 & PViews & PState & PReady & PArena & PFlag & PSmall70 & PSmall71 & Eleven & Count & PBytes).
 assert(PSize:Z.of_nat(List.length(AguaL.bytes(heap ready)243))+4<wordModulus).
 { rewrite(PBytes 243%nat),RInput;exact Size. }
 destruct(checker_front_retained_accepted_input pnames plevels plists pgraph ppersistent pscratch praw SourcePreludeParse.state userFuel ready final
 PState PUtf8 PReady PArena PFlag PSmall70 PSmall71 PSize User)as[records[Parsed Bound]].
 exists records;unfold frontInput in Parsed;rewrite(PBytes 243%nat),RInput in Parsed;exact Parsed.
Qed.
Print Assumptions checker_loaded_frontend_accepted_input.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerLoadedFrontendAcceptedInput.v').write_text(HEADER+TEXT)
 print('Generated loaded actual frontend accepted-input extraction; not compiled.')
if __name__=='__main__':main()
