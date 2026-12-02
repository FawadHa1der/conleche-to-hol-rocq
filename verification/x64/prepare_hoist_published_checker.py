#!/usr/bin/env python3
"""Compose the actual complete hoist call with staging allocation and publication."""
import argparse
from pathlib import Path
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import SourcePreparation SourcePreparationLength X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLPrepareOutput
 AguaLHoistMemoRelation AguaLHoistSeenMeaning AguaLRomNamesPins AguaLHoistFrame AguaLHoistSourceState AguaLAllocationFrame
 AguaLRuntimeSelectedReturn AguaCheckerReservedNameValues AguaCheckerHoistComplete
 AguaCheckerPrepareAfterHoist AguaCheckerPrepareAfterHoistRows AguaCheckerPrepareFrontRest AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaNameGraph AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLPrepareOutput AguaLHoistMemoRelation AguaLHoistSeenMeaning
 AguaLRomNamesPins AguaLHoistFrame AguaLHoistSourceState AguaLAllocationFrame AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerPrepareAfterRest checkerPrepareAfterHoist.
Theorem checker_prepare_hoist_published names levels lists graph persistent scratch handles nameHandles levelHandles raw declarations
 order count output oldNameTable table seen fuel s signal final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->nameScratchOpen names=false->ParamReady(heap s)->
 FullDeclarationArena levels(heap s)declarations->PreparationOutput(heap s)order(W 0)declarations output->U count=Z.of_nat(List.length output)->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)oldNameTable->
 HoistSparseRelation(MemoSchema 75(W 73))(heap s)table->SeenMeaning table seen->
 NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->U order+U count<=U(frontier(heap s))->U count<576460752303423488->
 locals s 2%nat=order->locals s 5%nat=count->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerPrepareAfterRest s=Ok(signal,final)->
 signal=Returned[W 0]/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)(fst(SourcePreparation.hoist output)).
Proof.
 intros SourceState Closed Params Arena Output Count Relation Seen SeenMean Pins Below Small LocalOrder LocalCount Run.
 rewrite checker_prepare_hoist_continuation in Run.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[2%nat]"hoist_nat_op_ground"[Var 2;Var 5]_
  s[order;count]signal final ltac:(cbn[evalArgs evalE bind];rewrite LocalOrder,LocalCount;reflexivity)Run)
  as[values[hoisted[Hoist Tail]]].
 destruct(checker_hoist_complete names levels lists graph persistent scratch handles nameHandles levelHandles raw declarations
  order count output oldNameTable table seen fuel s values hoisted SourceState Closed Params Arena Output Count Relation Seen SeenMean Pins Below Hoist)
  as[out[Values[Locals[Frame[Owned Rows]]]]];subst values;cbn[setLocs]in Tail.
 assert(After:TenSourceState names levels lists graph persistent scratch(heap hoisted)handles nameHandles levelHandles raw).
 { exact(hoist_source names levels lists graph persistent scratch(heap s)(heap hoisted)handles nameHandles levelHandles raw SourceState Frame). }
 assert(AfterParams:ParamReady(heap hoisted))by exact(hoist_parameters _ _ Frame Params).
 assert(AfterCount:U count=Z.of_nat(List.length(fst(SourcePreparation.hoist output)))).
 { rewrite SourcePreparationLength.hoist;exact Count. }
 apply(checker_prepare_after_hoist_rows names levels lists graph persistent scratch handles nameHandles levelHandles raw
  (fst(SourcePreparation.hoist output))fuel(setLoc hoisted 2 out)out count signal final After AfterParams Rows AfterCount Small Owned).
 - reflexivity.
 - cbn[locals setLoc];rewrite Locals;exact LocalCount.
 - exact Tail.
Qed.
Print Assumptions checker_prepare_hoist_published.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepareHoistPublished.v').write_text(TEXT)
 print('Generated actual hoist through full declaration publication; no compiler invoked.')
if __name__=='__main__':main()
