#!/usr/bin/env python3
"""Extract source input parsing from the actual check_a frontend acceptance guard."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from entry_frontend_prepare_resources_checker import TEXT as PRIOR
HEADER=PRIOR[:PRIOR.index('Theorem checker_entry_frontend_prepare_resources')]
TEXT=r'''
From ConLeche Require Import AguaLFrontRunResultShape AguaCheckerFrontRunInitialized AguaCheckerEntryAfterFrontend AguaCheckerLoadedFrontendAcceptedInput.
Theorem checker_entry_accepted_input input pins mode value fuel arguments values final:
 values<>[W 1]->Z.of_nat(List.length input)+4<wordModulus->
 run AguaCheckerSourceProgram fuel "check_a" arguments(setGlobal(initialHeap checkerTable input pins)mode value)=Ok(values,final)->
 exists records,AllFileInputLines(frontInput(initialHeap checkerTable input pins))0 records.
Proof.
 intros Accepted Size Run.
 destruct(checker_arena_entry input pins mode value fuel arguments values final Run)
 as(Caps & Prefix & k & signal & last & next & Fuel & Values & Final & Heap & Presize & Empty & Tail).
 destruct(checker_entry_frontend_calls k next signal last Tail)
 as(pinValues & pinned & preludeValues & prelude & frontValues & front & PinRun & PreludeRun & FrontRun & Rest).
 assert(SignalAccepted:retVal signal<>[W 1])by(rewrite <-Values;exact Accepted).
 destruct(checker_after_frontend_success k(setLocs front[1%nat]frontValues)signal last SignalAccepted Rest)as[FrontZero _].
 destruct(AguaLFrontRunResultShape.invocation AguaCheckerSourceProgram k "front_run" "front_init" "front_line"
 (setLocs prelude[2%nat]preludeValues)frontValues front checker_front_run_lookup FrontRun)as[returned Shape].
 subst frontValues;change(returned=W 0)in FrontZero;subst returned.
 assert(PreludeCall:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"builtin_prelude"[]pinned=
  Ok(preludeValues,State(heap prelude)(locals pinned))).
 { exact(invoke_caller_frame AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"builtin_prelude"[]
  (setLocs pinned[2%nat]pinValues)pinned preludeValues prelude eq_refl PreludeRun). }
 assert(UserCall:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"front_run"[](State(heap prelude)(locals pinned))=
  Ok([W 0],State(heap front)(locals pinned))).
 { exact(invoke_caller_frame AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"front_run"[]
  (setLocs prelude[2%nat]preludeValues)(State(heap prelude)(locals pinned))[W 0]front eq_refl FrontRun). }
 destruct(checker_loaded_frontend_accepted_input input pins mode value k k k next pinValues pinned preludeValues
 (State(heap prelude)(locals pinned))(State(heap front)(locals pinned))Caps Heap Prefix Size PinRun PreludeCall UserCall)
 as[records Parsed].
 exists records;exact Parsed.
Qed.
Print Assumptions checker_entry_accepted_input.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerEntryAcceptedInput.v').write_text(HEADER+TEXT)
 print('Generated actual check_a acceptance guard/source-history extraction; not compiled.')
if __name__=='__main__':main()
