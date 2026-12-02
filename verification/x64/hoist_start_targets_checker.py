#!/usr/bin/env python3
"""Connect an actual hoist_nat_op_ground invocation through its complete target phase."""
import argparse
from pathlib import Path
TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import SourceHoistTargets X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLPrepareOutput
 AguaLHoistMemoRelation AguaLHoistSeenMeaning AguaLRomNamesPins AguaLHoistEnvironment AguaLHoistExecutionState
 AguaLHoistOperationState AguaLHoistFrame AguaLAllocationFrame AguaLRuntimeSelectedReturn
 AguaCheckerHoistMemoClear AguaCheckerHoistIndexReady AguaCheckerHoistEntryTargets
 AguaCheckerReservedNameValues AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaNameGraph AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLPrepareOutput AguaLHoistMemoRelation AguaLHoistSeenMeaning
 AguaLRomNamesPins AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistOperationState AguaLHoistFrame AguaLAllocationFrame AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition checkerHoistStart:=FunDecl 2 7(Seq(Call[2%nat]"hn_clear"[])
 (Seq(Call[2%nat]"hoist_index_go"[Var 0;Var 1;Const(W 0)])checkerHoistAfterIndex)).
Theorem checker_hoist_start_lookup:lookup AguaCheckerSourceProgram "hoist_nat_op_ground"=Some checkerHoistStart.
Proof. unfold checkerHoistStart;rewrite <-checker_hoist_entry_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerHoistAfterIndex checkerHoistAfterScan.
Theorem checker_hoist_start_targets names levels lists graph persistent scratch handles nameHandles levelHandles st declarations
 order count output oldNameTable table seen fuel s values final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->nameScratchOpen names=false->ParamReady(heap s)->
 FullDeclarationArena levels(heap s)declarations->PreparationOutput(heap s)order(W 0)declarations output->U count=Z.of_nat(List.length output)->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)oldNameTable->
 HoistSparseRelation(MemoSchema 75(W 73))(heap s)table->SeenMeaning table seen->
 NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->U order+U count<=U(frontier(heap s))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_nat_op_ground"[order;count]s=Ok(values,final)->
 exists target stack scanned nameTable finalTable finalSeen signal last tailFuel,
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack count output
  (List.length output)(SourceHoistTargets.targets output)finalTable finalSeen(heap scanned)/\
 HoistFrame(heap s)(heap scanned)/\
 locals scanned 0%nat=order/\locals scanned 1%nat=count/\locals scanned 3%nat=target/\locals scanned 4%nat=stack/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram tailFuel)checkerHoistAfterScan(setLoc scanned 2(W 0))=Ok(signal,last)/\
 values=retVal signal/\final=State(heap last)(locals s).
Proof.
 intros SourceState Closed Params Arena Output Count Relation Seen SeenMean Pins Below Run.
 destruct(@invoke_body AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_nat_op_ground"
  checkerHoistStart[order;count]s values final checker_hoist_start_lookup Run)as[signal[last[Body[Values Final]]]].
 destruct fuel as[|fuel];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
  (Seq(Call[2%nat]"hn_clear"[])(Seq(Call[2%nat]"hoist_index_go"[Var 0;Var 1;Const(W 0)])checkerHoistAfterIndex))
  (State(heap s)(localsInit[order;count]))=Ok(signal,last))in Body.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[2%nat]"hn_clear"[]_
  (State(heap s)(localsInit[order;count]))[]signal last eq_refl Body)as[clearValues[cleared[Clear Tail1]]].
 destruct(checker_hn_clear_source fuel(State(heap s)(localsInit[order;count]))clearValues cleared oldNameTable Relation Clear)
  as[ClearValues[ClearLocals[Empty ClearFrame]]];subst clearValues;cbn[setLocs]in Tail1.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[2%nat]"hoist_index_go"[Var 0;Var 1;Const(W 0)]_
  (setLoc cleared 2(W 0))[order;count;W 0]signal last
  ltac:(cbn[evalArgs evalE bind setLoc locals];rewrite ClearLocals;reflexivity)Tail1)
  as[indexValues[indexed[Index Tail2]]].
 destruct(checker_hoist_index_ready names levels lists graph persistent scratch handles nameHandles levelHandles st declarations
  fuel fuel(State(heap s)(localsInit[order;count]))cleared indexed[W 0]indexValues order count output oldNameTable table seen
  SourceState Closed Params Arena Output Count Relation Seen SeenMean Pins Below Clear Index)
  as[_[IndexValues[IndexLocals[nameTable[Env[Ready[PinsIndexed[IndexFrame Frontier]]]]]]]];subst indexValues;cbn[setLocs]in Tail2.
 assert(Order:locals(setLoc indexed 2(W 0))0%nat=order)by(cbn[locals setLoc];rewrite IndexLocals;reflexivity).
 assert(CountLocal:locals(setLoc indexed 2(W 0))1%nat=count)by(cbn[locals setLoc];rewrite IndexLocals;reflexivity).
 destruct(checker_hoist_entry_targets names levels lists graph nameTable order count output table seen fuel(setLoc indexed 2(W 0))signal last
  Env Ready PinsIndexed Closed Order CountLocal Tail2)
  as[target[stack[scanned[finalTable[finalSeen[Retained[TargetFrame[FinalOrder[FinalCount[FinalTarget[FinalStack Tail]]]]]]]]]]].
 exists target,stack,scanned,nameTable,finalTable,finalSeen,signal,last,fuel.
 split;[exact Retained|split].
 - exact(AguaLHoistFrame.trans(heap s)(heap indexed)(heap scanned)IndexFrame TargetFrame).
 - exact(conj FinalOrder(conj FinalCount(conj FinalTarget(conj FinalStack(conj Tail(conj Values Final)))))).
Qed.
Print Assumptions checker_hoist_start_targets.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistStartTargets.v').write_text(TEXT)
 print('Generated original hoist invocation through actual clear/index/allocation/zero/target phase; no compiler invoked.')
if __name__=='__main__':main()
