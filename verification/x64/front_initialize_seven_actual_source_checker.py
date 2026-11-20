#!/usr/bin/env python3
"""Construct the mixed seven source invariant through actual front_init."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaExprGraph AguaLFrontExprReady AguaLFrontMemoryExprTable AguaLFrontSevenSourceState AguaLFrontDecodedIds
 AguaCheckerTable AguaCheckerCapacityStage AguaCheckerFrontInitializedExpr AguaCheckerFrontInitializedPool AguaCheckerFrontInitializedTripleStores
 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaExprGraph AguaLFrontExprReady AguaLFrontMemoryExprTable AguaLFrontSevenSourceState AguaLFrontDecodedIds.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque checkerTable checkerCapacitySlots AguaCheckerSourceProgram exec invoke.
Theorem checker_front_initialized_seven_source lists input pins mode value saved fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)=Ok(returned,final)->
 returned=[W 0] /\locals final=saved /\AguaL.bytes(heap final)243=input /\
 exists names levels levelValue,SevenSourceState names levels lists emptyExprGraph(heap final)[][(0%nat,levelValue)]StateD_init.
Proof.
 intros Caps Run.
 destruct(checker_front_initialized input pins mode value saved fuel returned final Caps Run)
 as[Returned[Locals[Input[Pool[Bounded[names[levels[nameValue[levelValue[Shared[Names Levels]]]]]]]]]]].
 destruct(checker_front_initialized_expr input pins mode value saved fuel returned final Caps Run)as[_[_[Observed[OldStore Table]]]].
 destruct(checker_front_initialized_triple_stores input pins mode value saved fuel returned final Caps Run)as[_[_ Stores]].
 split;[exact Returned|];split;[exact Locals|];split;[exact Input|];exists names,levels,levelValue.
 constructor;try assumption.
 - exists 0%nat,0%nat;split;[exact Table|constructor].
 - exists[(0%nat,nameValue)];exact Names.
Qed.
Print Assumptions checker_front_initialized_seven_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInitializedSevenSource.v').write_text(TEXT)
 print('Generated actual initialized mixed source invariant.')
if __name__=='__main__':main()
