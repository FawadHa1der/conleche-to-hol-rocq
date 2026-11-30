#!/usr/bin/env python3
"""Derive both inductive workspace length bounds from actual capacity checks and initialization."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCapacity AguaLCapacityStage AguaLAbiInitialHeap AguaLPresizeTables AguaLPresizeFrame
 AguaLFrontInductiveWorkCode AguaLFrontWorkSmallCalls AguaCheckerTable AguaCheckerCapacityStage AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLCapacity AguaLCapacityStage AguaLAbiInitialHeap AguaLPresizeTables AguaLPresizeFrame
 AguaLFrontInductiveWorkCode AguaLFrontWorkSmallCalls.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_inductive_workspace_slots:
 In(CapacitySlot(tier0 70)false)checkerCapacitySlots/\In(CapacitySlot(tier0 71)false)checkerCapacitySlots.
Proof. vm_compute;tauto. Qed.
Local Opaque checkerTable checkerCapacitySlots AguaCheckerSourceProgram exec invoke.
Theorem checker_presized_work_small input pins mode value:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 let m:=presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30 in
 WorkSmall m 70/\WorkSmall m 71.
Proof.
 intro Caps;cbn zeta;unfold WorkSmall;rewrite !(header_sizes(presize_tables_header_frame _ 243 5 28 30)).
 split;[exact(work_small_capacity _ _ 70 false(proj1 checker_inductive_workspace_slots)Caps)|
 exact(work_small_capacity _ _ 71 false(proj2 checker_inductive_workspace_slots)Caps)].
Qed.
Theorem checker_front_initialized_work_small input pins mode value saved fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)=Ok(returned,final)->
 WorkSmall(heap final)70/\WorkSmall(heap final)71.
Proof.
 intros Caps Run;destruct(checker_presized_work_small input pins mode value Caps)as[A B].
 split;[eapply work_small_call;[exact Run|exact A]|eapply work_small_call;[exact Run|exact B]].
Qed.
Print Assumptions checker_front_initialized_work_small.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInitializedWorkSmall.v').write_text(TEXT)
 print('Generated actual initialized workspace bounds from checked capacities.')
if __name__=='__main__':main()
