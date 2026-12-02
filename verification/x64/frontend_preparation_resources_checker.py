#!/usr/bin/env python3
"""Retain actual frontend marker, reserved pins and initialized hoist memo resources."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_name_views_history_checker import once
from front_name_views_builtin_checker import user_views
from front_name_views_retained_checker import IMPORT

def marked():
 text=user_views().replace('checker_builtin_user_frontend_views','checker_builtin_user_frontend_marked')
 text=once(text,'AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.',
  'AguaL.bytes(heap final)243=AguaL.bytes(heap s)243/\\readWord(heap final)(tier0 1)(W 240)=W 11.')
 return IMPORT+'From ConLeche Require Import AguaCheckerFrontendPreludeMarker.\n'+once(text,'rewrite Bytes;exact(PBytes 243%nat).',
  'split;[rewrite Bytes;exact(PBytes 243%nat)|rewrite(checker_frontend_marker userFuel ready values final User);exact Count].')

TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemory AguaLAbiInitialHeap AguaLCapacityStage AguaLPresizeTables
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaProtectedMemos AguaLArenaNameLevelState AguaLArenaNameGraphExtension
 AguaLHoistInitialMemos AguaLHoistMemoRelation AguaLHoistSeenMeaning AguaLPrepareHoistFrame AguaLRomNamesPins
 AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontInitialLiteralGraph AguaLFrontResetState
 AguaLFrontUtf8State AguaLFrontPreludePrefix AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode
 SourcePreludeParse AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord
 AguaCheckerTable AguaCheckerCapacityStage AguaCheckerPinStage AguaCheckerReservedNameValues
 AguaCheckerSourceProgram AguaCheckerReservedLoadedFrontendPins AguaCheckerReservedHoistMemoFrame AguaCheckerFrontendHoistFrame
 AguaCheckerBuiltinUserFrontendMarked.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAbiInitialHeap AguaLCapacityStage AguaLPresizeTables
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaProtectedMemos AguaLArenaNameLevelState AguaLArenaNameGraphExtension
 AguaLHoistInitialMemos AguaLHoistMemoRelation AguaLHoistSeenMeaning AguaLRomNamesPins
 AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontInitialLiteralGraph AguaLFrontResetState
 AguaLFrontUtf8State AguaLFrontPreludePrefix AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode
 AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram checkerTable checkerCapacitySlots checkerPinROM exec invoke U W SourcePreludeParse.state.
Theorem checker_loaded_frontend_prepare_resources input pins mode value records reservedFuel preludeFuel userFuel
 s reservedValues reserved preludeValues ready values final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 heap s=presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30->
 pins=checkerPinROM++skipn(List.length checkerPinROM)pins->
 Z.of_nat(List.length input)+4<wordModulus->AllFileInputLines(map(fun b=>Z.to_nat(UB b))input)0 records->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram reservedFuel)"intern_reserved_pins"[]s=Ok(reservedValues,reserved)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram preludeFuel)"builtin_prelude"[]reserved=Ok(preludeValues,ready)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram userFuel)"front_run"[]ready=Ok(values,final)->
 reservedValues=[W 0]/\preludeValues=[W 0]/\values=[W 0]/\
 exists names levels lists graph persistent scratch handles nameHandles levelHandles raw user,
 applyAllFileLines StateD_init records=inr user/\
 Utf8State raw(prependDeclarations(st_decls SourcePreludeParse.state)user)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)(st_decls raw)/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\readWord(heap final)(tier0 1)(W 240)=W 11/\
 HoistSparseRelation(MemoSchema 76(W 75))(heap final)(fun _=>None)/\
 HoistSparseRelation(MemoSchema 75(W 73))(heap final)(fun _=>None)/\SeenMeaning(fun _=>None)[]/\
 NamesPinned(heap final)(W 1)checkerReservedPrimaryNames.
Proof.
 intros Caps Heap PinPrefix Size Parsed Reserved Prelude User.
 destruct(checker_reserved_loaded_frontend_pins input pins mode value reservedFuel s reservedValues reserved Caps Heap PinPrefix Reserved)
 as(ReservedValues & rnames & rlevels & rlists & rgraph & RState & RParams & RArena & RFlag & RSmall70 & RSmall71 & RInput & RPins & PrimaryPins).
 assert(RSize:Z.of_nat(List.length(bytes(heap reserved)243))+4<wordModulus)by(rewrite RInput;exact Size).
 assert(RParsed:AllFileInputLines(frontInput(heap reserved))0 records)by(unfold frontInput;rewrite RInput;exact Parsed).
 destruct(checker_builtin_user_frontend_marked rnames rlevels rlists rgraph emptyLiteralRaw emptyLiteralRaw records preludeFuel userFuel
 reserved preludeValues ready values final RState RParams RArena RFlag RSmall70 RSmall71 RSize RParsed Prelude User)
 as(PreludeValues & Values & Locals & names & levels & lists & graph & persistent & scratch & handles & nameHandles & levelHandles & raw & user & Fold & Utf8 & Views & State & Params & Arena & Flag & Small70 & Small71 & Bytes & Marker).
 pose proof(checkerReservedHoistMemo_frame "intern_reserved_pins" reservedFuel[]s reservedValues reserved
  checkerReservedHoistMemo_intern_reserved_pins_member Reserved)as[SeenFrame NamesFrame].
 pose proof(checkerFrontendHoist_frame "builtin_prelude" preludeFuel[]reserved preludeValues ready
  checkerFrontendHoist_builtin_prelude_member Prelude)as PFrame.
 pose proof(checkerFrontendHoist_frame "front_run" userFuel[]ready values final
  checkerFrontendHoist_front_run_member User)as UFrame.
 pose proof(AguaLPrepareHoistFrame.trans _ _ _ PFrame UFrame)as Frame.
 assert(Initial:EmptyHoistMemos(heap s)).
 { rewrite Heap;apply(presized_hoist_memos checkerCapacitySlots);exact Caps. }
 assert(RSeen:HoistSparseRelation(MemoSchema 75(W 73))(heap reserved)(fun _=>None)).
 { eapply memo_frame_empty;[exact SeenFrame|apply Initial;left;reflexivity]. }
 assert(RNames:HoistSparseRelation(MemoSchema 76(W 75))(heap reserved)(fun _=>None)).
 { eapply memo_frame_empty;[exact NamesFrame|apply Initial;right;left;reflexivity]. }
 split;[exact ReservedValues|split;[exact PreludeValues|split;[exact Values|]]].
 exists names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,raw,user.
 split;[exact Fold|split;[exact Utf8|split;[exact State|split;[exact Params|split;[exact Arena|split;[exact Flag|split;[exact Marker|]]]]]]].
 split;[exact(AguaLPrepareHoistFrame.names _ _ _ Frame RNames)|split;[exact(AguaLPrepareHoistFrame.seen _ _ _ Frame RSeen)|split;[exact AguaLHoistSeenMeaning.empty|]]].
 exact(AguaLPrepareHoistFrame.pins rnames names rlevels levels(heap reserved)(heap final)(W 1)checkerReservedPrimaryNames Frame
  (eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ RState))
  (eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ State))Views PrimaryPins).
Qed.
Print Assumptions checker_loaded_frontend_prepare_resources.
'''

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 for name,text in [('AguaCheckerBuiltinUserFrontendMarked',marked()),('AguaCheckerLoadedFrontendPrepareResources',TEXT)]:
  (a.output/(name+'.v')).write_text(text)
 print('Generated actual loaded frontend preparation resources; not compiled.')
if __name__=='__main__':main()
