#!/usr/bin/env python3
"""Connect the original hoist allocation/zero/scan prefix to source targets."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program, Encoder
from grow_clear_checker import ROOT, SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_nat_op_ground');fn=functions[index];entry=fn[3];after_index=entry
 for _ in range(2):
  if after_index[0]!='seq':raise ValueError('original initialization prefix changed')
  after_index=after_index[2]
 after_scan=after_index
 for _ in range(4):
  if after_scan[0]!='seq':raise ValueError('original workspace/scan prefix changed')
  after_scan=after_scan[2]
 encoder=Encoder('AguaCheckerSource',data)
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import SourceHoistIndex SourceHoistTargets X64Words AguaL AguaLStage AguaLArenaMemory
 AguaLArenaNameGraph AguaLRomNamesPins AguaLHoistZero AguaLHoistEnvironment AguaLHoistExecutionState
 AguaLHoistOperationState AguaLHoistFrame AguaLAllocationFrame AguaLRuntimeSelectedReturn
 AguaCheckerIwAlloc AguaCheckerHoistZero AguaCheckerHoistOperationLoop AguaCheckerHoistWorkspaceInitial
 AguaCheckerReservedNameValues AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLRomNamesPins AguaLHoistZero AguaLHoistEnvironment
 AguaLHoistExecutionState AguaLHoistOperationState AguaLHoistFrame AguaLAllocationFrame AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerHoistAfterIndex:={encoder.stmt(after_index)}.
Definition checkerHoistAfterScan:={encoder.stmt(after_scan)}.
Theorem checker_hoist_entry_definition:AguaCheckerSourceFn{index:04d}=
 FunDecl 2 7(Seq(Call[2%nat]"hn_clear"[])
 (Seq(Call[2%nat]"hoist_index_go"[Var 0;Var 1;Const(W 0)])checkerHoistAfterIndex)).
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_workspace_prefix:checkerHoistAfterIndex=
 Seq(Call[3%nat]"iw_alloc"[Var 1])
 (Seq(Call[4%nat]"iw_alloc"[Var 1])
 (Seq(Call[2%nat]"hoist_zero"[Var 3;Var 1;Const(W 0)])
 (Seq(Call[2%nat]"hoist_targets_go"[Var 0;Var 1;Var 3;Var 4;Const(W 0)])checkerHoistAfterScan))).
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerHoistAfterIndex checkerHoistAfterScan.
Theorem checker_hoist_workspace_trace fuel order count s signal final:
 locals s 0%nat=order->locals s 1%nat=count->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerHoistAfterIndex s=Ok(signal,final)->
 exists target stack first second cleared scanned,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"iw_alloc"[count]s=Ok([target],first)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"iw_alloc"[count](setLoc first 3 target)=Ok([stack],second)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_zero"[target;count;W 0](setLoc second 4 stack)=Ok([W 0],cleared)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_targets_go"[order;count;target;stack;W 0](setLoc cleared 2(W 0))=Ok([W 0],scanned)/\\
 locals scanned 0%nat=order/\\locals scanned 1%nat=count/\\locals scanned 3%nat=target/\\locals scanned 4%nat=stack/\\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerHoistAfterScan(setLoc scanned 2(W 0))=Ok(signal,final).
Proof.
 intros Order Count Run;rewrite checker_hoist_workspace_prefix in Run.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[3%nat]"iw_alloc"[Var 1]_ s[count]signal final
  ltac:(cbn[evalArgs evalE bind];rewrite Count;reflexivity)Run)as[values1[first[First Tail1]]].
 destruct(checker_iw_alloc fuel s count values1 first First)as[target[Values1[Base1[Final1 Facts1]]]];subst values1;cbn[setLocs]in Tail1.
 assert(Locals1:locals first=locals s)by(rewrite Final1;reflexivity).
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[4%nat]"iw_alloc"[Var 1]_(setLoc first 3 target)[count]signal final
  ltac:(cbn[evalArgs evalE bind setLoc locals];rewrite Locals1,Count;reflexivity)Tail1)as[values2[second[Second Tail2]]].
 destruct(checker_iw_alloc fuel(setLoc first 3 target)count values2 second Second)as[stack[Values2[Base2[Final2 Facts2]]]];subst values2;cbn[setLocs]in Tail2.
 assert(Locals2:locals second=locals(setLoc first 3 target))by(rewrite Final2;reflexivity).
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[2%nat]"hoist_zero"[Var 3;Var 1;Const(W 0)]_(setLoc second 4 stack)[target;count;W 0]signal final
  ltac:(cbn[evalArgs evalE bind setLoc locals];rewrite Locals2;cbn[setLoc locals];rewrite Locals1,Count;reflexivity)Tail2)
  as[zeroValues[cleared[Zero Tail3]]].
 destruct(hoist_zero_execution AguaCheckerSourceProgram fuel "hoist_zero" target count(W 0)(setLoc second 4 stack)zeroValues cleared checker_hoist_zero_lookup Zero)
  as[ZeroValues ZeroFinal];subst zeroValues;cbn[setLocs]in Tail3.
 assert(Locals3:locals cleared=locals(setLoc second 4 stack))by(rewrite ZeroFinal;reflexivity).
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[2%nat]"hoist_targets_go"[Var 0;Var 1;Var 3;Var 4;Const(W 0)]_(setLoc cleared 2(W 0))[order;count;target;stack;W 0]signal final
  ltac:(cbn[evalArgs evalE bind setLoc locals];rewrite Locals3;cbn[setLoc locals];rewrite Locals2;cbn[setLoc locals];rewrite Locals1,Order,Count;reflexivity)Tail3)
  as[scanValues[scanned[Scan Tail4]]].
 destruct(checker_hoist_operation_loop_trace fuel order count target stack(W 0)(setLoc cleared 2(W 0))scanValues scanned Scan)
  as[ScanValues[Locals4 Trace]];subst scanValues;cbn[setLocs]in Tail4.
 exists target,stack,first,second,cleared,scanned;split;[exact First|split;[exact Second|split;[exact Zero|split;[exact Scan|]]]].
 rewrite Locals4;cbn[setLoc locals];rewrite Locals3;cbn[setLoc locals];rewrite Locals2;cbn[setLoc locals];rewrite Locals1,Order,Count.
 exact(conj eq_refl(conj eq_refl(conj eq_refl(conj eq_refl Tail4)))).
Qed.
Theorem checker_hoist_entry_targets names levels lists graph nameTable order count declarations table seen fuel s signal final:
 Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order(frontier(heap s))count declarations(heap s)->
 Ready graph nameTable table seen(heap s)->NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->
 AguaLArenaNameGraph.nameScratchOpen names=false->locals s 0%nat=order->locals s 1%nat=count->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerHoistAfterIndex s=Ok(signal,final)->
 exists target stack scanned finalTable finalSeen,
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack count declarations
  (List.length declarations)(SourceHoistTargets.targets declarations)finalTable finalSeen(heap scanned)/\\
 HoistFrame(heap s)(heap scanned)/\\
 locals scanned 0%nat=order/\\locals scanned 1%nat=count/\\locals scanned 3%nat=target/\\locals scanned 4%nat=stack/\\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerHoistAfterScan(setLoc scanned 2(W 0))=Ok(signal,final).
Proof.
 intros Env Ready Pins Closed Order Count Run.
 destruct(checker_hoist_workspace_trace fuel order count s signal final Order Count Run)
  as[target[stack[first[second[cleared[scanned[First[Second[Zero[Scan[FinalOrder[FinalCount[FinalTarget[FinalStack Tail]]]]]]]]]]]]]].
 destruct(checker_hoist_workspace_targets names levels lists graph nameTable order count declarations table seen
  fuel fuel fuel fuel s first second cleared scanned target stack[W 0][W 0]Env Ready Pins Closed First Second Zero Scan)
  as[finalTable[finalSeen[ZeroValues[ScanValues[Retained Frame]]]]].
 exists target,stack,scanned,finalTable,finalSeen;exact(conj Retained(conj Frame(conj FinalOrder(conj FinalCount(conj FinalTarget(conj FinalStack Tail)))))).
Qed.
Print Assumptions checker_hoist_workspace_trace.
Print Assumptions checker_hoist_entry_targets.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistEntryTargets.v').write_text(text)
 print('Generated exact original allocation/zero/scan prefix and source target composition; no compiler invoked.')
if __name__=='__main__':main()
