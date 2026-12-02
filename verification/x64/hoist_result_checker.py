#!/usr/bin/env python3
"""Complete the actual empty/nonempty hoist decision using its derived targets."""
import argparse
from pathlib import Path

TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import SourcePreparation SourceHoistTargets SourceHoistTargetBounds
 X64Words AguaL AguaLStage AguaLArenaMemory AguaLAllocationFrame AguaLHoistNoteState AguaLHoistEnvironment AguaLHoistOperationState
 AguaLHoistOrderedRows AguaLHoistFrame AguaLRuntimeSelectedReturn
 AguaCheckerReservedNameValues AguaCheckerHoistDecision AguaCheckerHoistApplyOutput AguaCheckerHoistApplyOwned
 AguaCheckerHoistEntryTargets AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLAllocationFrame AguaLHoistNoteState AguaLHoistEnvironment
 AguaLHoistOperationState AguaLHoistOrderedRows AguaLHoistFrame AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerHoistAfterScan.
Theorem checker_hoist_result names levels lists graph nameTable order target stack total declarations sourceIndex table seen
 fuel s signal final:
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack total declarations sourceIndex
  (SourceHoistTargets.targets declarations)table seen(heap s)->
 locals s 0%nat=order->locals s 1%nat=total->locals s 3%nat=target->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerHoistAfterScan s=Ok(signal,final)->
 exists out,signal=Returned[out]/\HoistFrame(heap s)(heap final)/\
 (U out+U total<=U(frontier(heap final)))%Z/\OrderedRows levels(heap final)out(fst(SourcePreparation.hoist declarations)).
Proof.
 intros RetainedState Order Total Target Run.
 pose proof RetainedState as[Env Ready Note Pins Frontier WeakerBounds].
 pose proof Env as[Names Lists Observed Parameters Index Bounded Rows Count OrderTarget].
 pose proof Note as[Geometry TargetCount Targets Stack StackCount Marked Distinct].
 destruct Geometry as[TargetStack[Small Room]].
 assert(TargetOwned:U target+U total<=U(frontier(heap s)))by(pose proof(U_range total);lia).
 assert(OrderOwned:U order+U total<=U(frontier(heap s)))by(pose proof(U_range total);lia).
 destruct(checker_hoist_decision names levels lists graph nameTable order target stack total declarations sourceIndex
  (SourceHoistTargets.targets declarations)table seen fuel s signal final RetainedState Order Total Target Run)
  as[[Empty[Signal Heap]]|[Nonempty[decision[applied[applyValues[Heap[Apply[Signal FinalHeap]]]]]]]].
 - exists order;split;[exact Signal|split].
   + rewrite Heap;apply AguaLHoistFrame.refl.
   + split;[rewrite Heap;exact OrderOwned|].
     rewrite Heap;unfold SourcePreparation.hoist;rewrite Empty;exact Rows.
 - assert(Bound:SourceHoistTargetBounds.TargetBelow(List.length(SourceHoistTargets.targets declarations))
    (SourceHoistTargets.targets declarations)).
   { rewrite SourceHoistTargets.targets_length;apply SourceHoistTargetBounds.targets_bounded. }
   destruct(checker_hoist_apply_source_rows names levels lists graph fuel order total target
    (SourceHoistTargets.targets declarations)declarations decision applyValues applied
    ltac:(rewrite Heap;exact Names)ltac:(rewrite Heap;exact Lists)ltac:(rewrite Heap;exact Observed)
    ltac:(rewrite Heap;exact Parameters)ltac:(rewrite Heap;exact Rows)
    ltac:(symmetry;apply SourceHoistTargets.targets_length)
    ltac:(rewrite Heap;exact TargetOwned)ltac:(rewrite Heap;exact OrderOwned)TargetCount
    ltac:(rewrite Heap;exact Targets)Bound Apply)as[out[Values[Locals[Frame Result]]]].
   destruct(checker_hoist_apply_owned fuel order total target decision applyValues applied Apply)as[ownedOut[OwnedValues Top]].
   rewrite Values in OwnedValues;injection OwnedValues as Same;subst ownedOut.
   exists out;split.
   + rewrite Values in Signal;cbn[hd]in Signal;exact Signal.
   + split.
     * rewrite <-Heap,FinalHeap;exact Frame.
     * split;[rewrite FinalHeap;lia|].
       rewrite FinalHeap;unfold SourcePreparation.hoist;rewrite Nonempty;exact Result.
Qed.
Print Assumptions checker_hoist_result.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistResult.v').write_text(TEXT)
 print('Generated complete original hoist decision result; no compiler invoked.')
if __name__=='__main__':main()
