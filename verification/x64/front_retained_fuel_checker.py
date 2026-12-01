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
From ConLeche Require Import AguaLFuel AguaCheckerFrontRetainedRun.
Theorem checker_front_retained_any_fuel names levels lists graph persistent scratch st rich records fuel s returned final:
 TenSourceState names levels lists graph persistent scratch(heap s)[][][](clearedSourceState st)->
 Utf8State st rich->ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls st)->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 AllFileInputLines(frontInput(heap s))0 records->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_run"[]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\
 exists names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' raw' rich',
 applyAllFileLines(resetSourceDeclarations(st_decls rich))records=inr rich'/\Utf8State raw' rich'/\
 TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' raw'/\
 ParamReady(heap final)/\FullDeclarationArena levels'(heap final)(st_decls raw')/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\
 AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.
Proof.
 intros Before Utf8 Ready Arena Flag Small70 Small71 Size Parsed Run.
 set(budget:=Nat.max fuel(checkerLineRecBudget(heap s)+List.length records+4)).
 assert(Lift:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram budget)"front_run"[]s=Ok(returned,final)).
 { apply(@AguaLFuel.invoke_extends AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(exec AguaCheckerSourceProgram budget)).
   - intros command state result Success;exact(@AguaLFuel.exec_success_more AguaCheckerSourceProgram fuel budget command state result
     ltac:(unfold budget;apply Nat.le_max_l)Success).
   - exact Run. }
 exact(checker_front_retained_run names levels lists graph persistent scratch st rich records budget s returned final
 Before Utf8 Ready Arena Flag Small70 Small71 Size Parsed ltac:(unfold budget;apply Nat.le_max_r)Lift).
Qed.
Print Assumptions checker_front_retained_any_fuel.

'''

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontRetainedFuel.v').write_text(TEXT)
 print('Generated original retained frontend execution theorem.')
if __name__=='__main__':main()
