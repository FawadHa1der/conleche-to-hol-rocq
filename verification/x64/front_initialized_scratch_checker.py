#!/usr/bin/env python3
"""Derive scratch closure from the actual loaded heap and front_init execution."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemory AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaNameGraph AguaLArenaUniverseListGraph AguaLArenaExprGraph AguaLFrontInitialLiteralGraph AguaLFrontTenSourceState AguaLFrontScratchClosed
 AguaCheckerTable AguaCheckerCapacityStage AguaCheckerSourceProgram AguaCheckerFrontInitializedTenSource AguaCheckerFrontControlFlag.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaNameGraph AguaLArenaUniverseListGraph AguaLArenaExprGraph AguaLFrontInitialLiteralGraph AguaLFrontTenSourceState AguaLFrontScratchClosed.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque checkerTable checkerCapacitySlots AguaCheckerSourceProgram exec invoke.
Theorem checker_front_init_scratch_flag input pins mode value saved fuel returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)=Ok(returned,final)->
 readWord(heap final)(tier0 1)(W 1)=W 0.
Proof.
 intro Run;rewrite(checker_front_control_flag "front_init" fuel [] _ returned final checker_front_init_control_member Run).
 apply presized_scratch_flag.
Qed.
Theorem checker_front_initialized_scratch input pins mode value saved fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)=Ok(returned,final)->
 returned=[W 0]/\locals final=saved/\AguaL.bytes(heap final)243=input/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\
 exists names levels nameValue levelValue,
 TenSourceState names levels emptyUniverseListGraph emptyExprGraph emptyLiteralRaw emptyLiteralRaw(heap final)[][(0%nat,nameValue)][(0%nat,levelValue)]StateD_init/\
 nameScratchOpen names=false.
Proof.
 intros Caps Run;destruct(checker_front_initialized_ten_source input pins mode value saved fuel returned final Caps Run)
 as[Returned[Locals[Input[names[levels[nameValue[levelValue Source]]]]]]].
 pose proof(checker_front_init_scratch_flag input pins mode value saved fuel returned final Run)as Flag.
 split;[exact Returned|split;[exact Locals|split;[exact Input|split;[exact Flag|]]]].
 exists names,levels,nameValue,levelValue;split;[exact Source|eapply source_name_scratch_closed;[exact Source|exact Flag]].
Qed.
Theorem checker_front_line_scratch_flag fuel cursor s returned final:
 readWord(heap s)(tier0 1)(W 1)=W 0->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_line"[cursor]s=Ok(returned,final)->
 readWord(heap final)(tier0 1)(W 1)=W 0.
Proof.
 intros Zero Run;rewrite(checker_front_control_flag "front_line" fuel[cursor]s returned final checker_front_line_control_member Run);exact Zero.
Qed.
Theorem checker_front_run_scratch_flag input pins mode value saved fuel args returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_run"args
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)=Ok(returned,final)->
 readWord(heap final)(tier0 1)(W 1)=W 0.
Proof.
 intro Run;rewrite(checker_front_control_flag "front_run" fuel args _ returned final checker_front_run_control_member Run).
 apply presized_scratch_flag.
Qed.
Theorem checker_front_run_name_scratch_closed input pins mode value saved fuel args returned final
 names levels lists graph persistent scratch handles nameHandles levelHandles raw:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_run"args
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)=Ok(returned,final)->
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw->
 nameScratchOpen names=false.
Proof.
 intros Run State;eapply source_name_scratch_closed;[exact State|].
 exact(checker_front_run_scratch_flag input pins mode value saved fuel args returned final Run).
Qed.
Print Assumptions checker_front_run_name_scratch_closed.
Print Assumptions checker_front_initialized_scratch.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInitializedScratch.v').write_text(TEXT)
 print('Generated actual initialized scratch closure and full frontend source state.')
if __name__=='__main__':main()
