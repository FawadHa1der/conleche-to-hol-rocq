#!/usr/bin/env python3
"""Prove original frontend execution with retained physical graphs and declaration prefix."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontPreludePrefix AguaLFrontResetState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode
 AguaLFrontWorkSmallCalls AguaCheckerSourceProgram AguaCheckerFrontRetainedInitArena AguaCheckerFrontControlFlag.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontPreludePrefix AguaLFrontResetState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLFrontWorkSmallCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
From ConLeche Require Import AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord AguaLFrontRunCode AguaLFrontRunInitialization
 AguaCheckerFrontLineRecComplete AguaCheckerFrontRetainedInitReady AguaCheckerFrontRunInitialized AguaCheckerFrontAllFileRunTail AguaCheckerFrontBasicLoopBudget.
Import AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord AguaLFrontRunCode AguaLFrontRunInitialization.
Local Opaque U W add.

Theorem checker_front_retained_run names levels lists graph persistent scratch st rich records fuel s returned final:
 TenSourceState names levels lists graph persistent scratch(heap s)[][][](clearedSourceState st)->
 Utf8State st rich->ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls st)->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 AllFileInputLines(frontInput(heap s))0 records->
 (checkerLineRecBudget(heap s)+List.length records+4<=fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_run"[]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\
 exists names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' raw' rich',
 applyAllFileLines(resetSourceDeclarations(st_decls rich))records=inr rich'/\Utf8State raw' rich'/\
 TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' raw'/\
 ParamReady(heap final)/\FullDeclarationArena levels'(heap final)(st_decls raw')/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\
 AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.
Proof.
 intros Before Utf8 Ready Arena Flag Small70 Small71 Size Parsed Enough Run.
 destruct(front_run_initialization AguaCheckerSourceProgram fuel "front_run" "front_init" "front_line" s returned final checker_front_run_lookup Run)
 as[k[initValues[ready[signal[last[Fuel[Init[Tail[Return Final]]]]]]]]].
 destruct(checker_front_retained_init_ready names levels lists graph persistent scratch st rich k(State(heap s)(localsInit[]))initValues ready
 Before Utf8 Ready Arena Flag Small70 Small71 Init)
 as[InitReturn[InitLocals[Bytes[ReadyAfter[FlagAfter[Small70After[Small71After[initNames[initLevels[nv[lv[Initial[InitialUtf8 InitialArena]]]]]]]]]]]]].
 subst initValues fuel.
 assert(Source:frontInput(heap(setLocs ready[1%nat][W 0]))=frontInput(heap s)).
 { change(frontInput(heap ready)=frontInput(heap s));unfold frontInput;rewrite(Bytes 243%nat);reflexivity. }
 assert(Cursor:locals(setLocs ready[1%nat][W 0])0=W(Z.of_nat 0)).
 { cbn[setLocs setLoc locals Nat.eqb hd tl];rewrite InitLocals;reflexivity. }
 assert(ReadySize:Z.of_nat(List.length(AguaL.bytes(heap(setLocs ready[1%nat][W 0]))243))+4<wordModulus).
 { change(Z.of_nat(List.length(AguaL.bytes(heap ready)243))+4<wordModulus);rewrite(Bytes 243%nat);exact Size. }
 assert(ReadyEnough:(checkerLineRecBudget(heap(setLocs ready[1%nat][W 0]))+List.length records+4<=Datatypes.S k)%nat).
 { change(checkerLineRecBudget(heap ready)+List.length records+4<=Datatypes.S k)%nat.
   rewrite(checker_line_budget_input(heap s)(heap ready)(Bytes 243%nat));exact Enough. }
 destruct(checker_front_run_all_file_tail(frontInput(heap s))0 records k(setLocs ready[1%nat][W 0])signal last
 initNames initLevels lists graph persistent scratch[][(0%nat,nv)][(0%nat,lv)]
 (resetSourceDeclarations(st_decls st))(resetSourceDeclarations(st_decls rich))
 Parsed Source Cursor ltac:(change(0<wordModulus);reflexivity)ReadySize ReadyEnough Initial InitialUtf8 ReadyAfter InitialArena FlagAfter Small70After Small71After Tail)
 as(Signal & finalNames & finalLevels & finalLists & finalGraph & finalPersistent & finalScratch & handles & nameHandles & levelHandles & raw & richFinal & Fold & Utf8Final & Last & ReadyFinal & ArenaFinal & FlagFinal & Small70Final & Small71Final & FinalInput).
 subst signal final;cbn[retVal]in Return;split;[exact Return|split;[reflexivity|]].
 exists finalNames,finalLevels,finalLists,finalGraph,finalPersistent,finalScratch,handles,nameHandles,levelHandles,raw,richFinal.
 split;[exact Fold|split;[exact Utf8Final|split;[exact Last|split;[exact ReadyFinal|split;[exact ArenaFinal|split;[exact FlagFinal|split;[exact Small70Final|split;[exact Small71Final|]]]]]]]].
 cbn[heap];rewrite FinalInput;exact(Bytes 243%nat).
Qed.
Print Assumptions checker_front_retained_run.

'''

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontRetainedRun.v').write_text(TEXT)
 print('Generated original retained frontend execution theorem.')
if __name__=='__main__':main()
