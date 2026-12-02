#!/usr/bin/env python3
"""Derive the full operation-scan initializer from the original zeroing call."""
import argparse
from pathlib import Path
TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import SourceHoistIndex X64Words AguaL AguaLArenaMemory AguaLRomNamesPins
 AguaLPrepFrontWriteMeaning AguaLHoistZero AguaLHoistZeroPreserve AguaLHoistZeroInitial AguaLHoistEnvironment
 AguaLHoistExecutionState AguaLHoistOperationState AguaLHoistFrame AguaLAllocationFrame
 AguaCheckerHoistZero AguaCheckerReservedNameValues AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLRomNamesPins AguaLPrepFrontWriteMeaning
 AguaLHoistZero AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistOperationState AguaLHoistFrame AguaLAllocationFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_zero_initial names levels lists graph nameTable order target stack total declarations table seen
 fuel s values final:
 Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order target total declarations(heap s)->
 Ready graph nameTable table seen(heap s)->NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->
 PreparationWorkspace(heap s)target stack total->U stack+U total<=U(frontier(heap s))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_zero"[target;total;W 0]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack total declarations 0
  (repeat None(List.length declarations))table seen(heap final)/\HoistFrame(heap s)(heap final).
Proof.
 intros Env Ready Pins Geometry Frontier Call.
 destruct(hoist_zero_execution AguaCheckerSourceProgram fuel "hoist_zero" target total(W 0)s values final
  checker_hoist_zero_lookup Call)as[Values Final];subst final;cbn[heap locals].
 assert(Count:Z.to_nat(U total-U(W 0))=List.length declarations).
 { rewrite(environment_total _ _ _ _ _ _ _ _ _ _ _ Env);change(U(W 0))with 0;rewrite Z.sub_0_r,Nat2Z.id;reflexivity. }
 rewrite Count;split;[exact Values|split;[reflexivity|split]].
 - exact(AguaLHoistZeroInitial.initial names levels lists graph nameTable checkerReservedPrimaryNames
    order target stack total declarations table seen(heap s)Env Ready Pins Geometry Frontier).
 - apply AguaLHoistZeroPreserve.frame.
Qed.
Print Assumptions checker_hoist_zero_initial.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistZeroInitial.v').write_text(TEXT)
 print('Generated original zeroing call to complete initial scan state; no compiler invoked.')
if __name__=='__main__':main()
