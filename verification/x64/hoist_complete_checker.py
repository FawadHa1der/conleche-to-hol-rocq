#!/usr/bin/env python3
"""Connect the complete actual hoist invocation to source-ordered declaration rows."""
import argparse
from pathlib import Path
TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import SourcePreparation SourceHoistTargets X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLPrepareOutput
 AguaLHoistMemoRelation AguaLHoistSeenMeaning AguaLRomNamesPins AguaLHoistEnvironment AguaLHoistExecutionState
 AguaLHoistOperationState AguaLHoistFrame AguaLAllocationFrame AguaLRuntimeSelectedReturn
 AguaCheckerHoistMemoClear AguaCheckerHoistIndexReady AguaCheckerHoistEntryTargets
 AguaLHoistOrderedRows AguaCheckerHoistStartTargets AguaCheckerHoistResult AguaCheckerReservedNameValues AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaNameGraph AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLPrepareOutput AguaLHoistMemoRelation AguaLHoistSeenMeaning
 AguaLRomNamesPins AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistOperationState AguaLHoistOrderedRows AguaLHoistFrame AguaLAllocationFrame AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerHoistAfterIndex checkerHoistAfterScan.
Theorem checker_hoist_complete names levels lists graph persistent scratch handles nameHandles levelHandles st declarations
 order count output oldNameTable table seen fuel s values final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->nameScratchOpen names=false->ParamReady(heap s)->
 FullDeclarationArena levels(heap s)declarations->PreparationOutput(heap s)order(W 0)declarations output->U count=Z.of_nat(List.length output)->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)oldNameTable->
 HoistSparseRelation(MemoSchema 75(W 73))(heap s)table->SeenMeaning table seen->
 NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->U order+U count<=U(frontier(heap s))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_nat_op_ground"[order;count]s=Ok(values,final)->
 exists out,values=[out]/\locals final=locals s/\HoistFrame(heap s)(heap final)/\
 (U out+U count<=U(frontier(heap final)))%Z/\OrderedRows levels(heap final)out(fst(SourcePreparation.hoist output)).
Proof.
 intros SourceState Closed Params Arena Output Count Relation Seen SeenMean Pins Below Run.
 destruct(checker_hoist_start_targets names levels lists graph persistent scratch handles nameHandles levelHandles st declarations
  order count output oldNameTable table seen fuel s values final SourceState Closed Params Arena Output Count Relation Seen SeenMean Pins Below Run)
  as(target & stack & scanned & nameTable & finalTable & finalSeen & signal & last & tailFuel & RetainedState & PrefixFrame & Order & Total & Target & Stack & Tail & Values & Final).
 destruct(checker_hoist_result names levels lists graph nameTable order target stack count output(List.length output)finalTable finalSeen
  tailFuel(setLoc scanned 2(W 0))signal last RetainedState
  ltac:(cbn[locals setLoc];exact Order)ltac:(cbn[locals setLoc];exact Total)ltac:(cbn[locals setLoc];exact Target)Tail)
  as[out[Signal[TailFrame[Owned Result]]]].
 rewrite Signal in Values;cbn[retVal]in Values.
 exists out;split;[exact Values|split;[rewrite Final;reflexivity|split]].
 - rewrite Final;exact(AguaLHoistFrame.trans(heap s)(heap scanned)(heap last)PrefixFrame TailFrame).
 - split;[rewrite Final;exact Owned|rewrite Final;exact Result].
Qed.
Print Assumptions checker_hoist_complete.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistComplete.v').write_text(TEXT)
 print('Generated complete original hoist source-row result; no compiler invoked.')
if __name__=='__main__':main()
