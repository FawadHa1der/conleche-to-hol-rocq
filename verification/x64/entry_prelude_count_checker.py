#!/usr/bin/env python3
"""Derive the literal prelude count at the original preparation boundary without supplied user parse evidence."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLStage AguaLAbiInitialHeap AguaLArenaMemory AguaLFrontInitialLiteralGraph
 AguaCheckerSourceProgram AguaCheckerTable AguaCheckerPresizePrefix AguaCheckerEntryFrontendCalls
 AguaCheckerReservedLoadedFrontend AguaCheckerBuiltinPreludeSource AguaCheckerFrontControlFlag AguaCheckerFrontPreludeCount.
Import ListNotations X64Words AguaL AguaLStage AguaLAbiInitialHeap AguaLArenaMemory AguaLFrontInitialLiteralGraph.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke run checkerTable checkerArenaTail checkerAfterFrontend U W.
Theorem checker_entry_prelude_count input pins mode value fuel arguments values final:
 run AguaCheckerSourceProgram fuel "check_a" arguments(setGlobal(initialHeap checkerTable input pins)mode value)=Ok(values,final)->
 exists k signal last frontValues front,
 fuel=Datatypes.S k/\values=retVal signal/\final=heap last/\
 readWord(heap front)(tier0 1)(W 240)=W 11/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)checkerAfterFrontend(setLocs front[1%nat]frontValues)=Ok(signal,last).
Proof.
 intro Run;destruct(checker_arena_entry input pins mode value fuel arguments values final Run)
 as(Caps & Prefix & k & signal & last & next & Fuel & Values & Final & Heap & Presize & Empty & Tail).
 destruct(checker_entry_frontend_calls k next signal last Tail)
 as(pinValues & pinned & preludeValues & prelude & frontValues & front & PinRun & PreludeRun & FrontRun & Rest).
 destruct(checker_reserved_loaded_frontend input pins mode value k next pinValues pinned Caps Heap Prefix PinRun)
 as(PinValues & names & levels & lists & graph & Before & Ready & Arena & Flag & Small70 & Small71 & Input & Pins).
 destruct(checker_builtin_prelude_source names levels lists graph emptyLiteralRaw emptyLiteralRaw k(setLocs pinned[2%nat]pinValues)
 preludeValues prelude Before Ready Arena Flag Small70 Small71 PreludeRun)
 as(PreludeValues & PreludeLocals & pnames & plevels & plists & pgraph & ppersistent & pscratch & raw & Utf8 & After & ReadyAfter & ArenaAfter & FlagAfter & Small70After & Small71After & Eleven & Count & Bytes).
 pose proof(checker_front_prelude_count "front_run" k[](setLocs prelude[2%nat]preludeValues)frontValues front
 checker_front_run_control_member FrontRun)as Preserved.
 exists k,signal,last,frontValues,front;split;[exact Fuel|split;[exact Values|split;[exact Final|split]]].
 - rewrite Preserved;exact Count.
 - exact Rest.
Qed.
Print Assumptions checker_entry_prelude_count.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerEntryPreludeCount.v').write_text(TEXT)
 print('Generated original entry prelude count11 independent of user parse assumptions.')
if __name__=='__main__':main()
