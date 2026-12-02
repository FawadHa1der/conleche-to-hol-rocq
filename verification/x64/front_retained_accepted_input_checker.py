#!/usr/bin/env python3
"""Extract the complete original source input history from accepted front_run."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_retained_run_checker import TEXT as PRIOR
HEADER=PRIOR[:PRIOR.index('Theorem checker_front_retained_run')]
TEXT=r'''
From Stdlib Require Import micromega.Lia.
From ConLeche Require Import AguaLFuel AguaCheckerFrontRunAcceptedTail.
Theorem checker_front_retained_accepted_input names levels lists graph persistent scratch st rich fuel s final:
 TenSourceState names levels lists graph persistent scratch(heap s)[][][](clearedSourceState st)->
 Utf8State st rich->ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls st)->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_run"[]s=Ok([W 0],final)->
 exists records,AllFileInputLines(frontInput(heap s))0 records/\
 (List.length records<=List.length(frontInput(heap s)))%nat.
Proof.
 intros Before Utf8 Ready Arena Flag Small70 Small71 Size Run.
 set(budget:=Nat.max fuel(checkerLineRecBudget(heap s)+List.length(frontInput(heap s))+4)).
 assert(Lift:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram budget)"front_run"[]s=Ok([W 0],final)).
 { apply(@AguaLFuel.invoke_extends AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(exec AguaCheckerSourceProgram budget)).
   - intros command state result Success;exact(@AguaLFuel.exec_success_more AguaCheckerSourceProgram fuel budget command state result
     ltac:(unfold budget;apply Nat.le_max_l)Success).
   - exact Run. }
 assert(Enough:(checkerLineRecBudget(heap s)+List.length(frontInput(heap s))+4<=budget)%nat)by(unfold budget;apply Nat.le_max_r).
 destruct(front_run_initialization AguaCheckerSourceProgram budget "front_run" "front_init" "front_line" s[W 0]final checker_front_run_lookup Lift)
 as[k[initValues[ready[signal[last[Fuel[Init[Tail[Return Final]]]]]]]]].
 destruct(checker_front_retained_init_ready names levels lists graph persistent scratch st rich k(State(heap s)(localsInit[]))initValues ready
 Before Utf8 Ready Arena Flag Small70 Small71 Init)
 as[InitReturn[InitLocals[Bytes[ReadyAfter[FlagAfter[Small70After[Small71After[initNames[initLevels[nv[lv[Initial[InitialUtf8 InitialArena]]]]]]]]]]]]].
 subst initValues.
 assert(Signal:signal=Returned[W 0]).
 { destruct signal as[| |values];cbn[retVal]in Return;try discriminate;f_equal;exact(eq_sym Return). }
 subst signal.
 assert(Source:frontInput(heap(setLocs ready[1%nat][W 0]))=frontInput(heap s)).
 { change(frontInput(heap ready)=frontInput(heap s));unfold frontInput;rewrite(Bytes 243%nat);reflexivity. }
 assert(Cursor:locals(setLocs ready[1%nat][W 0])0=W(Z.of_nat 0)).
 { cbn[setLocs setLoc locals Nat.eqb hd tl];rewrite InitLocals;reflexivity. }
 assert(Counter:U(locals(setLocs ready[1%nat][W 0])3)<=Z.of_nat 0).
 { cbn[setLocs setLoc locals Nat.eqb hd tl];rewrite InitLocals;change(0<=0);lia. }
 assert(ReadySize:Z.of_nat(List.length(AguaL.bytes(heap(setLocs ready[1%nat][W 0]))243))+4<wordModulus).
 { change(Z.of_nat(List.length(AguaL.bytes(heap ready)243))+4<wordModulus);rewrite(Bytes 243%nat);exact Size. }
 assert(ReadyEnough:(checkerLineRecBudget(heap(setLocs ready[1%nat][W 0]))+(List.length(frontInput(heap s))-0)+4<=Datatypes.S k)%nat).
 { change(checkerLineRecBudget(heap ready)+(List.length(frontInput(heap s))-0)+4<=Datatypes.S k)%nat.
   rewrite(checker_line_budget_input(heap s)(heap ready)(Bytes 243%nat));rewrite Fuel in Enough;lia. }
 destruct(checker_front_run_accepted_tail(frontInput(heap s))0 k(setLocs ready[1%nat][W 0])last
 initNames initLevels lists graph persistent scratch[][(0%nat,nv)][(0%nat,lv)]
 (resetSourceDeclarations(st_decls st))(resetSourceDeclarations(st_decls rich))
 Source Cursor ltac:(change(0<wordModulus);reflexivity)Counter ReadySize ReadyEnough Initial InitialUtf8 ReadyAfter InitialArena FlagAfter Small70After Small71After Tail)
 as[records[Parsed Count]].
 exists records;split;[exact Parsed|lia].
Qed.
Print Assumptions checker_front_retained_accepted_input.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontRetainedAcceptedInput.v').write_text(HEADER+TEXT)
 print('Generated actual accepted front_run/input-history extraction with constructed fuel and initialization; not compiled.')
if __name__=='__main__':main()
