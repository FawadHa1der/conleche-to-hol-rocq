#!/usr/bin/env python3
"""Connect original check_a loading, reserved initialization, builtin prelude and user frontend to physical source rows."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend SourcePreludeParse X64Words AguaL AguaLStage AguaLInvokeCallerFrame AguaLAbiInitialHeap AguaLPresizeTables
 AguaLArenaMemory AguaLFrontInitialLiteralGraph AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontPreludePrefix AguaLFrontResetState
 AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord
 AguaCheckerSourceProgram AguaCheckerTable AguaCheckerPresizePrefix AguaCheckerEntryFrontendCalls AguaCheckerReservedLoadedFrontend AguaCheckerBuiltinUserFrontend.
Import ListNotations X64Words AguaL AguaLStage AguaLInvokeCallerFrame AguaLAbiInitialHeap AguaLPresizeTables
 AguaLArenaMemory AguaLFrontInitialLiteralGraph AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontPreludePrefix AguaLFrontResetState
 AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke run checkerTable checkerArenaTail checkerAfterFrontend SourcePreludeParse.state U W.
Theorem checker_entry_frontend_source input pins mode value records fuel arguments values final:
 Z.of_nat(List.length input)+4<wordModulus->
 AllFileInputLines(frontInput(initialHeap checkerTable input pins))0 records->
 run AguaCheckerSourceProgram fuel "check_a" arguments(setGlobal(initialHeap checkerTable input pins)mode value)=Ok(values,final)->
 exists k signal last front names levels lists graph persistent scratch handles nameHandles levelHandles raw user,
 fuel=Datatypes.S k/\values=retVal signal/\final=heap last/\
 applyAllFileLines StateD_init records=inr user/\Utf8State raw(prependDeclarations(st_decls SourcePreludeParse.state)user)/\
 TenSourceState names levels lists graph persistent scratch(heap front)handles nameHandles levelHandles raw/\
 ParamReady(heap front)/\FullDeclarationArena levels(heap front)(st_decls raw)/\
 readWord(heap front)(tier0 1)(W 1)=W 0/\WorkSmall(heap front)70/\WorkSmall(heap front)71/\
 bytes(heap front)243=input/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)checkerAfterFrontend(setLocs front[1%nat][W 0])=Ok(signal,last).
Proof.
 intros Size Parsed Run.
 destruct(checker_arena_entry input pins mode value fuel arguments values final Run)
 as(Caps & Prefix & k & signal & last & next & Fuel & Values & Final & Heap & Presize & Empty & Tail).
 destruct(checker_entry_frontend_calls k next signal last Tail)
 as(pinValues & pinned & preludeValues & prelude & frontValues & front & PinRun & PreludeRun & FrontRun & Rest).
 destruct(checker_reserved_loaded_frontend input pins mode value k next pinValues pinned Caps Heap Prefix PinRun)
 as(PinValues & pnames & plevels & plists & pgraph & PState & PReady & PArena & PFlag & PSmall70 & PSmall71 & PInput & PPins).
 assert(UserCall:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"front_run"[]prelude=
 Ok(frontValues,State(heap front)(locals prelude))).
 { exact(invoke_caller_frame AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"front_run"[]
 (setLocs prelude[2%nat]preludeValues)prelude frontValues front eq_refl FrontRun). }
 assert(PSize:Z.of_nat(List.length(bytes(heap(setLocs pinned[2%nat]pinValues))243))+4<wordModulus).
 { cbn[heap setLocs setLoc];rewrite PInput;exact Size. }
 assert(PParsed:AllFileInputLines(frontInput(heap(setLocs pinned[2%nat]pinValues)))0 records).
 { unfold frontInput in *;cbn[heap setLocs setLoc];rewrite PInput;exact Parsed. }
 destruct(checker_builtin_user_frontend pnames plevels plists pgraph emptyLiteralRaw emptyLiteralRaw records k k
 (setLocs pinned[2%nat]pinValues)preludeValues prelude frontValues(State(heap front)(locals prelude))
 PState PReady PArena PFlag PSmall70 PSmall71 PSize PParsed PreludeRun UserCall)
 as(PreludeValues & FrontValues & Locals & names & levels & lists & graph & persistent & scratch & handles & nameHandles & levelHandles & raw & user & Fold & Utf8 & StateAfter & ReadyAfter & ArenaAfter & FlagAfter & Small70After & Small71After & BytesAfter).
 subst frontValues.
 exists k,signal,last,front,names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,raw,user.
 split;[exact Fuel|split;[exact Values|split;[exact Final|split;[exact Fold|split;[exact Utf8|split;[exact StateAfter|split;[exact ReadyAfter|split;[exact ArenaAfter|split;[exact FlagAfter|split;[exact Small70After|split;[exact Small71After|]]]]]]]]]]].
 cbn[heap setLocs setLoc]in BytesAfter.
 split;[rewrite BytesAfter;exact PInput|exact Rest].
Qed.
Print Assumptions checker_entry_frontend_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerEntryFrontendSource.v').write_text(TEXT)
 print('Generated original check_a prefix through retained prelude and all-kinds user frontend.')
if __name__=='__main__':main()
