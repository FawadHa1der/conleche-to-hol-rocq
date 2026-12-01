#!/usr/bin/env python3
"""Derive preparation workspace ownership from the loaded original check_a execution."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap AguaLArenaMemory AguaLFrontHighControlFrame AguaLFrontLowArrayFrame
 AguaCheckerSourceProgram AguaCheckerTable AguaCheckerEntryAfterFrontend AguaCheckerEntryPreparation AguaCheckerPrepareWorkspace.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLArenaMemory AguaLFrontHighControlFrame AguaLFrontLowArrayFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke run checkerTable checkerAfterPreparation checkerPrepareAfterZero U W.
Theorem checker_entry_workspace input pins mode value fuel arguments values final:
 values<>[W 1]->
 run AguaCheckerSourceProgram fuel "check_a" arguments(setGlobal(initialHeap checkerTable input pins)mode value)=Ok(values,final)->
 exists entryFuel prepareFuel signal last frontValues front preparedValues prepared prepareSignal prepareLast count out used first allocated cleared,
 fuel=Datatypes.S entryFuel/\entryFuel=Datatypes.S prepareFuel/\values=retVal signal/\final=heap last/\
 readWord(heap front)(tier0 1)(W 240)=W 11/\count=readWord(heap front)(tier0 67)(W 0)/\
 11<=U count/\U count<576460752303423488/\
 out=readWord(heap front)(tier0 1)(W 200)/\U used=U out+U count/\
 U used+U count<wordModulus/\U used+U count<=Z.of_nat(List.length(words(heap front)(tier0 200)))/\
 HighControlFrame(heap front)(heap first)/\HighControlFrame(heap first)(heap allocated)/\LowArrayFrame(heap allocated)(heap cleared)/\
 (forall offset,U offset<U count->readWord(heap cleared)(tier0 200)(add used offset)=W 0)/\
 (forall address,(U address<U used\/U used+U count<=U address)->readWord(heap cleared)(tier0 200)address=readWord(heap front)(tier0 200)address)/\
 locals cleared 0%nat=W 11/\locals cleared 1%nat=count/\locals cleared 2%nat=out/\locals cleared 3%nat=used/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram entryFuel)"prepare_prelude"[](setLocs front[1%nat]frontValues)=Ok(preparedValues,prepared)/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram prepareFuel)checkerPrepareAfterZero(setLoc cleared 4(W 0))=Ok(prepareSignal,prepareLast)/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram entryFuel)checkerAfterPreparation(setLocs prepared[2%nat]preparedValues)=Ok(signal,last).
Proof.
 intros Accepted Run.
 destruct(checker_entry_preparation input pins mode value fuel arguments values final Accepted Run)
 as(entryFuel & prepareFuel & signal & last & frontValues & front & preparedValues & prepared & prepareSignal & prepareLast & count &
 Fuel & PrepareFuel & Values & Final & Prelude & Count & Lower & Upper & Prepare & Body & Tail).
 destruct(checker_prepare_workspace prepareFuel(setLoc(setLoc(State(heap front)(localsInit[]))0(W 11))1 count)count prepareSignal prepareLast eq_refl Body)
 as(out & used & first & allocated & cleared & Call1 & Call2 & Call3 & Out & Adjacent & Small & Room & Frame1 & Frame2 & Frame3 & Zero & Outside & Local0 & Local1 & Local2 & Local3 & Rest).
 cbn[heap setLoc locals]in Out,Room,Frame1,Outside,Local0.
 exists entryFuel,prepareFuel,signal,last,frontValues,front,preparedValues,prepared,prepareSignal,prepareLast,count,out,used,first,allocated,cleared.
 repeat first[assumption|split].
Qed.
Print Assumptions checker_entry_workspace.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerEntryWorkspace.v').write_text(TEXT)
 print('Generated loaded checker entry with derived disjoint preparation workspace and zero marks.')
if __name__=='__main__':main()
