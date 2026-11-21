#!/usr/bin/env python3
"""Construct the mixed ten source invariant through actual front_init."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaExprGraph AguaLFrontExprReady AguaLFrontFullMemoryExprTable AguaLFrontTenSourceState AguaLFrontInitialLiteralGraph AguaLFrontAuxiliaryInvariant AguaLArenaUniverseListGraph AguaLFrontDecodedIds
 AguaCheckerTable AguaCheckerCapacityStage AguaCheckerFrontInitializedExpr AguaCheckerFrontInitializedPool AguaCheckerFrontInitializedTripleStores AguaCheckerFrontInitializedAuxiliary
 AguaCheckerSourceProgram AguaCheckerFrontInitializedEightSource AguaCheckerFrontInitializedLiteralGraph.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaExprGraph AguaLFrontExprReady AguaLFrontFullMemoryExprTable AguaLFrontTenSourceState AguaLFrontInitialLiteralGraph AguaLFrontAuxiliaryInvariant AguaLArenaUniverseListGraph AguaLFrontDecodedIds.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque checkerTable checkerCapacitySlots AguaCheckerSourceProgram exec invoke.
Theorem checker_front_initialized_ten_source input pins mode value saved fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)=Ok(returned,final)->
 returned=[W 0] /\locals final=saved /\AguaL.bytes(heap final)243=input /\
 exists names levels nameValue levelValue,TenSourceState names levels emptyUniverseListGraph emptyExprGraph emptyLiteralRaw emptyLiteralRaw(heap final)[][(0%nat,nameValue)][(0%nat,levelValue)]StateD_init.
Proof.
 intros Caps Run.
 destruct(checker_front_initialized_eight_source input pins mode value saved fuel returned final Caps Run)
 as(Returned & Locals & Input & names & levels & nameValue & levelValue & Initial).
 destruct(checker_front_initialized_literal_graph input pins mode value saved fuel returned final Caps Run)as[_[_ Literals]].
 split;[exact Returned|split;[exact Locals|split;[exact Input|exists names,levels,nameValue,levelValue;constructor;assumption]]].
Qed.
Print Assumptions checker_front_initialized_ten_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInitializedTenSource.v').write_text(TEXT)
 print('Generated actual initialized mixed-ten concrete source invariant.')
if __name__=='__main__':main()
