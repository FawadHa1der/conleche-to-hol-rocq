#!/usr/bin/env python3
"""Bind actual literal closure execution to the exact source worklist run."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import SourceHoistPushWalk X64Words AguaL AguaLArenaMemory AguaLHoistEnvironment AguaLHoistExecutionState
 AguaLHoistNoteState AguaLHoistFrame AguaLHoistNoteOutside AguaLHoistCloseStepResult AguaLHoistCloseRunSource
 AguaCheckerHoistCloseGo AguaCheckerHoistCloseStep AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistNoteState
 AguaLHoistFrame AguaLHoistNoteOutside AguaLHoistCloseStepResult AguaLHoistCloseRunSource.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_close_go_source names levels lists graph nameTable lookup order target stack total declarations
 fuel index count sourceIndex targets entries s values final table seen:
 Environment names levels lists graph nameTable lookup order target total declarations(heap s)->
 Ready graph nameTable table seen(heap s)->NoteState(heap s)target stack total count targets entries->
 U index=Z.of_nat sourceIndex->(sourceIndex<List.length declarations)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_close_go"[index;order;target;stack;count]s=Ok(values,final)->
 exists finalTargets finalTable finalSeen,values=[W 0]/\locals final=locals s/\
 SourceHoistPushWalk.Run lookup sourceIndex(Dependencies declarations)targets entries finalTargets/\
 Environment names levels lists graph nameTable lookup order target total declarations(heap final)/\
 Ready graph nameTable finalTable finalSeen(heap final)/\NoteState(heap final)target stack total(W 0)finalTargets[]/\
 HoistFrame(heap s)(heap final)/\Outside target stack total(heap s)(heap final)/\
 (forall address,address<>W 73->address<>W 74->readWord(heap final)(tier0 1)address=readWord(heap s)(tier0 1)address).
Proof.
 intros Env Ready State Index Bound Call.
 destruct(checker_hoist_close_go_trace fuel index order target stack count s values final Call)as[Values[Locals Trace]].
 assert(Sound:StepSound AguaCheckerSourceProgram "hoist_deps_of" names levels lists graph nameTable lookup order target stack total declarations).
 { unfold StepSound;exact(checker_hoist_close_step names levels lists graph nameTable lookup order target stack total declarations). }
 destruct(AguaLHoistCloseRunSource.trace AguaCheckerSourceProgram "hoist_deps_of" names levels lists graph nameTable lookup order target stack total declarations
 Sound index count(heap s)(heap final)Trace sourceIndex targets entries table seen Env Ready State Index Bound)
 as[finalTargets[finalTable[finalSeen Result]]].
 exists finalTargets,finalTable,finalSeen;exact(conj Values(conj Locals Result)).
Qed.
Print Assumptions checker_hoist_close_go_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistCloseSource.v').write_text(TEXT)
 print('Generated actual literal closure execution to exact source worklist correspondence.')
if __name__=='__main__':main()
