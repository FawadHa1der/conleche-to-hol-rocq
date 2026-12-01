#!/usr/bin/env python3
"""Derive the original preparation count interval from a non-error loaded checker result."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap AguaLArenaMemory AguaCheckerSourceProgram AguaCheckerTable
 AguaCheckerEntryPreludeCount AguaCheckerEntryAfterFrontend AguaCheckerPreparePreludeHead.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLArenaMemory.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke run checkerTable checkerAfterPreparation checkerPrepareAfterHead U W.
Theorem checker_entry_preparation input pins mode value fuel arguments values final:
 values<>[W 1]->
 run AguaCheckerSourceProgram fuel "check_a" arguments(setGlobal(initialHeap checkerTable input pins)mode value)=Ok(values,final)->
 exists entryFuel prepareFuel signal last frontValues front preparedValues prepared prepareSignal prepareLast count,
 fuel=Datatypes.S entryFuel/\entryFuel=Datatypes.S prepareFuel/\values=retVal signal/\final=heap last/\
 readWord(heap front)(tier0 1)(W 240)=W 11/\
 count=readWord(heap front)(tier0 67)(W 0)/\11<=U count/\U count<576460752303423488/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram entryFuel)"prepare_prelude"[](setLocs front[1%nat]frontValues)=Ok(preparedValues,prepared)/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram prepareFuel)checkerPrepareAfterHead
 (setLoc(setLoc(State(heap front)(localsInit[]))0(W 11))1 count)=Ok(prepareSignal,prepareLast)/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram entryFuel)checkerAfterPreparation(setLocs prepared[2%nat]preparedValues)=Ok(signal,last).
Proof.
 intros Accepted Run;destruct(checker_entry_prelude_count input pins mode value fuel arguments values final Run)
 as(entryFuel & signal & last & frontValues & front & Fuel & Values & Final & CountEleven & Rest).
 assert(SignalAccepted:retVal signal<>[W 1])by(rewrite <-Values;exact Accepted).
 destruct(checker_after_frontend_success entryFuel(setLocs front[1%nat]frontValues)signal last SignalAccepted Rest)
 as(FrontZero & preparedValues & prepared & Prepare & Tail).
 destruct(checker_prepare_prelude_head entryFuel(setLocs front[1%nat]frontValues)preparedValues prepared Prepare)
 as(prepareFuel & prepareSignal & prepareLast & preludeCount & count & PrepareFuel & PreparedValues & PreparedFinal & Prelude & Count & Order & Bound & Body).
 change(preludeCount=readWord(heap front)(tier0 1)(W 240))in Prelude;rewrite CountEleven in Prelude;subst preludeCount.
 exists entryFuel,prepareFuel,signal,last,frontValues,front,preparedValues,prepared,prepareSignal,prepareLast,count.
 exact(conj Fuel(conj PrepareFuel(conj Values(conj Final(conj CountEleven(conj Count(conj Order(conj Bound(conj Prepare(conj Body Tail)))))))))).
Qed.
Print Assumptions checker_entry_preparation.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerEntryPreparation.v').write_text(TEXT)
 print('Generated loaded entry preparation with derived count11 and nonwrapping row range.')
if __name__=='__main__':main()
