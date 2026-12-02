#!/usr/bin/env python3
"""Derive target/stack geometry and initial scan state from the three actual calls."""
import argparse
from pathlib import Path
TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import SourceHoistIndex SourceHoistTargets X64Words AguaL AguaLArenaMemory AguaLRomNamesPins
 AguaLArenaNameGraph AguaLPrepFrontWriteMeaning AguaLIwAlloc AguaLIwAllocStrong AguaLHoistEnvironment AguaLHoistExecutionState
 AguaLHoistOperationState AguaLHoistFrame AguaLHoistPinNamesFrame AguaLAllocationFrame AguaLAllocationEnvironment
 AguaLAllocationReady AguaCheckerIwAlloc AguaCheckerHoistOperationSource AguaCheckerHoistZeroInitial AguaCheckerReservedNameValues AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLRomNamesPins AguaLPrepFrontWriteMeaning
 AguaLIwAlloc AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistOperationState AguaLHoistFrame AguaLAllocationFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W frontier.
Theorem checker_hoist_workspace_initial names levels lists graph nameTable order total declarations table seen
 fuelTarget fuelStack fuelZero s allocatedTarget allocatedStack final target stack values:
 Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order(frontier(heap s))total declarations(heap s)->
 Ready graph nameTable table seen(heap s)->NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuelTarget)"iw_alloc"[total]s=Ok([target],allocatedTarget)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuelStack)"iw_alloc"[total](setLoc allocatedTarget 3 target)=Ok([stack],allocatedStack)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuelZero)"hoist_zero"[target;total;W 0](setLoc allocatedStack 4 stack)=Ok(values,final)->
 values=[W 0]/\locals final=locals(setLoc(setLoc s 3 target)4 stack)/\
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack total declarations 0
  (repeat None(List.length declarations))table seen(heap final)/\HoistFrame(heap s)(heap final).
Proof.
 intros Env Ready Pins First Second Zero.
 pose proof(AguaLIwAllocStrong.invocation AguaCheckerSourceProgram fuelTarget "iw_alloc" s total[target]allocatedTarget
  checker_iw_alloc_lookup First)as FirstFrame.
 pose proof(AguaLIwAllocStrong.invocation AguaCheckerSourceProgram fuelStack "iw_alloc"(setLoc allocatedTarget 3 target)total[stack]allocatedStack
  checker_iw_alloc_lookup Second)as SecondFrame;cbn[heap setLoc]in SecondFrame.
 destruct(checker_iw_alloc fuelTarget s total[target]allocatedTarget First)
  as[base[Values[Base[Final[Room[Small[Frontier[Control Workspace]]]]]]]];injection Values as BaseEq;subst base.
 destruct(checker_iw_alloc fuelStack(setLoc allocatedTarget 3 target)total[stack]allocatedStack Second)
  as[base[Values2[Base2[Final2[Room2[Small2[Frontier2[Control2 Workspace2]]]]]]]];injection Values2 as BaseEq2;subst base;cbn[heap setLoc]in Room2,Small2,Workspace2.
 change(target=frontier(heap s))in Base;change(stack=frontier(heap allocatedTarget))in Base2.
 assert(Stack:U stack=U target+U total)by(rewrite Base2;exact Frontier).
 assert(Frame:AllocationFrame(heap s)(heap allocatedStack))by(eapply AguaLAllocationFrame.trans;[exact FirstFrame|exact SecondFrame]).
 assert(Below:U order+U total<=U(frontier(heap s)))by(exact(environment_order _ _ _ _ _ _ _ _ _ _ _ Env)).
 assert(Environment:Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order target total declarations(heap allocatedStack)).
 { rewrite Base;exact(AguaLAllocationEnvironment.environment names levels lists graph nameTable(SourceHoistIndex.build declarations)
    order(frontier(heap s))total declarations(heap s)(heap allocatedStack)Frame Below Env). }
 assert(Ready2:AguaLHoistExecutionState.Ready graph nameTable table seen(heap allocatedStack)).
 { exact(AguaLAllocationReady.ready graph nameTable table seen(heap s)(heap allocatedStack)Frame Ready). }
 assert(Pins2:NamesPinned(heap allocatedStack)(W 1)checkerReservedPrimaryNames).
 { exact(AguaLHoistPinNamesFrame.ordered names(heap s)(heap allocatedStack)(W 1)checkerReservedPrimaryNames
    (environment_names _ _ _ _ _ _ _ _ _ _ _ Env)(allocation_hoist _ _ Frame)
    (allocation_arrays _ _ Frame(tier0 128)ltac:(discriminate)ltac:(discriminate))Pins). }
 assert(Geometry:PreparationWorkspace(heap allocatedStack)target stack total).
 { split;[lia|split;[exact Small2|rewrite Workspace2;exact Room2]]. }
 destruct(checker_hoist_zero_initial names levels lists graph nameTable order target stack total declarations table seen
  fuelZero(setLoc allocatedStack 4 stack)values final Environment Ready2 Pins2 Geometry ltac:(change(U stack+U total<=U(readWord(heap allocatedStack)(tier0 1)(W 200)));rewrite Frontier2;lia)Zero)
  as[ValuesZero[Locals[Retained ZeroFrame]]].
 split;[exact ValuesZero|split].
 - rewrite Locals,Final2;cbn[locals setLoc];rewrite Final;reflexivity.
 - split;[exact Retained|exact(AguaLHoistFrame.trans(heap s)(heap allocatedStack)(heap final)(allocation_hoist _ _ Frame)ZeroFrame)].
Qed.
Theorem checker_hoist_workspace_targets names levels lists graph nameTable order total declarations table seen
 fuelTarget fuelStack fuelZero fuelScan s allocatedTarget allocatedStack cleared final target stack zeroValues values:
 Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order(frontier(heap s))total declarations(heap s)->
 Ready graph nameTable table seen(heap s)->NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->
 AguaLArenaNameGraph.nameScratchOpen names=false->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuelTarget)"iw_alloc"[total]s=Ok([target],allocatedTarget)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuelStack)"iw_alloc"[total](setLoc allocatedTarget 3 target)=Ok([stack],allocatedStack)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuelZero)"hoist_zero"[target;total;W 0](setLoc allocatedStack 4 stack)=Ok(zeroValues,cleared)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuelScan)"hoist_targets_go"[order;total;target;stack;W 0](setLoc cleared 2(W 0))=Ok(values,final)->
 exists finalTable finalSeen,zeroValues=[W 0]/\values=[W 0]/\
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack total declarations
  (List.length declarations)(SourceHoistTargets.targets declarations)finalTable finalSeen(heap final)/\HoistFrame(heap s)(heap final).
Proof.
 intros Env Ready Pins Closed First Second Zero Scan.
 destruct(checker_hoist_workspace_initial names levels lists graph nameTable order total declarations table seen
  fuelTarget fuelStack fuelZero s allocatedTarget allocatedStack cleared target stack zeroValues Env Ready Pins First Second Zero)
  as[ZeroValues[Locals[Initial InitialFrame]]].
 destruct(checker_hoist_operation_source names levels lists graph nameTable order target stack total declarations
  fuelScan(setLoc cleared 2(W 0))values final table seen Initial Closed Scan)
  as[finalTable[finalSeen[Values[FinalLocals[Retained FinalFrame]]]]].
 exists finalTable,finalSeen;split;[exact ZeroValues|split;[exact Values|split;[exact Retained|]]].
 exact(AguaLHoistFrame.trans(heap s)(heap cleared)(heap final)InitialFrame FinalFrame).
Qed.
Print Assumptions checker_hoist_workspace_initial.
Print Assumptions checker_hoist_workspace_targets.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistWorkspaceInitial.v').write_text(TEXT)
 print('Generated actual allocation/zero calls to complete scan initialization; no compiler invoked.')
if __name__=='__main__':main()
