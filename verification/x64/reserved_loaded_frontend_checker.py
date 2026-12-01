#!/usr/bin/env python3
"""Derive the reserved initializer's frontend entry invariant from the actual presized loader heap."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLAbiInitialHeap AguaLCapacityStage AguaLPresizeTables
 AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaUniverseListGraph AguaLArenaExprGraph
 AguaLFrontInitialLiteralGraph AguaLFrontTenSourceState AguaLFrontResetState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLArenaMemory
 AguaCheckerTable AguaCheckerCapacityStage AguaCheckerPinStage AguaCheckerSourceProgram
 AguaCheckerFrontPresizedTenSource AguaCheckerReservedFrontendReady.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLCapacityStage AguaLPresizeTables
 AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaUniverseListGraph AguaLArenaExprGraph
 AguaLFrontInitialLiteralGraph AguaLFrontTenSourceState AguaLFrontResetState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLArenaMemory.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Local Opaque checkerTable checkerCapacitySlots checkerPinROM AguaCheckerSourceProgram exec invoke.
Theorem checker_reserved_loaded_frontend input pins mode value fuel s values final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 heap s=presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30->
 pins=checkerPinROM++skipn(List.length checkerPinROM)pins->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_reserved_pins"[]s=Ok(values,final)->
 values=[W 0]/\exists names levels lists graph,
 TenSourceState names levels lists graph emptyLiteralRaw emptyLiteralRaw(heap final)[][][](clearedSourceState StateD_init)/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)[]/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\
 bytes(heap final)243=input/\bytes(heap final)244=pins.
Proof.
 intros Caps Heap Prefix Run.
 pose proof(checker_presized_ten_source input pins mode value Caps)as Initial;cbn zeta in Initial.
 rewrite <-Heap in Initial.
 destruct Initial as(Before & Ready & Arena & Flag & Small70 & Small71).
 assert(Bytes:forall array,bytes(heap s)array=bytes(initialHeap checkerTable input pins)array).
 { intro array;rewrite Heap;unfold presizeTablesMem;rewrite !presize_mem_bytes;reflexivity. }
 assert(Input:bytes(heap s)244=checkerPinROM++skipn(List.length checkerPinROM)(bytes(heap s)244)).
 { rewrite Bytes;exact Prefix. }
 destruct(checker_reserved_frontend_ready emptyNameGraph emptyLevelGraph emptyUniverseListGraph emptyExprGraph emptyLiteralRaw emptyLiteralRaw
 fuel s values final Before Ready Arena Flag Small70 Small71 Input Run)
 as(Values & names & levels & lists & graph & After & ReadyAfter & ArenaAfter & FlagAfter & Small70After & Small71After & BytesAfter).
 split;[exact Values|exists names,levels,lists,graph].
 split;[exact After|split;[exact ReadyAfter|split;[exact ArenaAfter|split;[exact FlagAfter|split;[exact Small70After|split;[exact Small71After|]]]]]].
 split;rewrite BytesAfter,Bytes;reflexivity.
Qed.
Print Assumptions checker_reserved_loaded_frontend.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedLoadedFrontend.v').write_text(TEXT)
 print('Generated checked loader/presize to complete reserved frontend initialization.')
if __name__=='__main__':main()
