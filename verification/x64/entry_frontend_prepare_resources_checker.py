#!/usr/bin/env python3
"""Connect actual check_a frontend calls to retained preparation resources."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend SourcePreludeParse X64Words AguaL AguaLStage AguaLInvokeCallerFrame AguaLAbiInitialHeap AguaLPresizeTables
 AguaLArenaMemory AguaLArenaMemoLayout AguaLHoistMemoRelation AguaLHoistSeenMeaning AguaLRomNamesPins
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontPreludePrefix AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena
 AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord AguaCheckerReservedNameValues
 AguaCheckerSourceProgram AguaCheckerTable AguaCheckerPresizePrefix AguaCheckerEntryFrontendCalls AguaCheckerLoadedFrontendPrepareResources.
Import ListNotations X64Words AguaL AguaLStage AguaLInvokeCallerFrame AguaLAbiInitialHeap AguaLPresizeTables
 AguaLArenaMemory AguaLArenaMemoLayout AguaLHoistMemoRelation AguaLHoistSeenMeaning AguaLRomNamesPins
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontPreludePrefix AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena
 AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke run checkerTable checkerArenaTail checkerAfterFrontend SourcePreludeParse.state U W.
Theorem checker_entry_frontend_prepare_resources input pins mode value records fuel arguments values final:
 Z.of_nat(List.length input)+4<wordModulus->
 AllFileInputLines(frontInput(initialHeap checkerTable input pins))0 records->
 run AguaCheckerSourceProgram fuel "check_a" arguments(setGlobal(initialHeap checkerTable input pins)mode value)=Ok(values,final)->
 exists k signal last front names levels lists graph persistent scratch handles nameHandles levelHandles raw user,
 fuel=Datatypes.S k/\values=retVal signal/\final=heap last/\
 applyAllFileLines StateD_init records=inr user/\Utf8State raw(prependDeclarations(st_decls SourcePreludeParse.state)user)/\
 TenSourceState names levels lists graph persistent scratch(heap front)handles nameHandles levelHandles raw/\
 ParamReady(heap front)/\FullDeclarationArena levels(heap front)(st_decls raw)/\
 readWord(heap front)(tier0 1)(W 1)=W 0/\readWord(heap front)(tier0 1)(W 240)=W 11/\
 HoistSparseRelation(MemoSchema 76(W 75))(heap front)(fun _=>None)/\
 HoistSparseRelation(MemoSchema 75(W 73))(heap front)(fun _=>None)/\SeenMeaning(fun _=>None)[]/\
 NamesPinned(heap front)(W 1)checkerReservedPrimaryNames/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)checkerAfterFrontend(setLocs front[1%nat][W 0])=Ok(signal,last).
Proof.
 intros Size Parsed Run;destruct(checker_arena_entry input pins mode value fuel arguments values final Run)
 as(Caps & Prefix & k & signal & last & next & Fuel & Values & Final & Heap & Presize & Empty & Tail).
 destruct(checker_entry_frontend_calls k next signal last Tail)
 as(pinValues & pinned & preludeValues & prelude & frontValues & front & PinRun & PreludeRun & FrontRun & Rest).
 assert(PreludeCall:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"builtin_prelude"[]pinned=
  Ok(preludeValues,State(heap prelude)(locals pinned))).
 { exact(invoke_caller_frame AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"builtin_prelude"[]
  (setLocs pinned[2%nat]pinValues)pinned preludeValues prelude eq_refl PreludeRun). }
 assert(UserCall:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"front_run"[](State(heap prelude)(locals pinned))=
  Ok(frontValues,State(heap front)(locals pinned))).
 { exact(invoke_caller_frame AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"front_run"[]
  (setLocs prelude[2%nat]preludeValues)(State(heap prelude)(locals pinned))frontValues front eq_refl FrontRun). }
 destruct(checker_loaded_frontend_prepare_resources input pins mode value records k k k next pinValues pinned preludeValues
 (State(heap prelude)(locals pinned))frontValues(State(heap front)(locals pinned))Caps Heap Prefix Size Parsed PinRun PreludeCall UserCall)
 as(PinValues & PreludeValues & FrontValues & names & levels & lists & graph & persistent & scratch & handles & nameHandles & levelHandles & raw & user & Fold & Utf8 & StateAfter & ReadyAfter & ArenaAfter & FlagAfter & Marker & Names & Seen & SeenMeaning & Pins).
 subst frontValues.
 exists k,signal,last,front,names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,raw,user.
 exact(conj Fuel(conj Values(conj Final(conj Fold(conj Utf8(conj StateAfter(conj ReadyAfter(conj ArenaAfter(conj FlagAfter(conj Marker(conj Names(conj Seen(conj SeenMeaning(conj Pins Rest)))))))))))))).
Qed.
Print Assumptions checker_entry_frontend_prepare_resources.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerEntryFrontendPrepareResources.v').write_text(TEXT)
 print('Generated loaded check_a frontend preparation-resource bridge; not compiled.')
if __name__=='__main__':main()
