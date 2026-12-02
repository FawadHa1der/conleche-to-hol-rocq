#!/usr/bin/env python3
"""Connect the literal hoist_apply calls to source-ordered physical output."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
from embed_checker import read_program

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_apply')
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLArenaMemory AguaLAllocationFrame SourceHoistSort SourceHoistTargetBounds
 AguaLHoistTargetArray AguaLHoistApplyAllocate AguaLHoistApplyInitial AguaLHoistApplyPrefixFrame
 AguaLHoistEmissionFrame AguaLHoistApplyOutput AguaLHoistCopyRows AguaLHoistFrame AguaLPinVectorWrites
 AguaLArenaNameStores AguaLArenaUniverseListPhysical AguaLArenaExprObservation AguaLFrontParamPutRoom
 AguaLHoistOrderedRows AguaLHoistOutputRows AguaLRuntimeSelectedReturn
 AguaCheckerIwAlloc AguaCheckerHoistZero AguaCheckerHoistApplyInitial AguaCheckerHoistApplyStages
 AguaCheckerSourceProgram AguaCheckerSourcePartPART.
Import ListNotations Syntax X64Words AguaL AguaLStage AguaLArenaMemory AguaLAllocationFrame AguaLHoistTargetArray
 AguaLHoistEmissionFrame AguaLHoistFrame AguaLPinVectorWrites AguaLRuntimeSelectedReturn
 AguaLArenaNameStores AguaLArenaUniverseListPhysical AguaLArenaExprObservation AguaLFrontParamPutRoom AguaLHoistOrderedRows.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec U W.
Theorem checker_hoist_apply_output fuel order total target targets s values final:
 (U target+U total<=U(frontier(heap s)))%Z->(U order+U total<=U(frontier(heap s)))%Z->
 U total=Z.of_nat(List.length targets)->TargetArray(heap s)target targets->
 SourceHoistTargetBounds.TargetBelow(List.length targets)targets->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_apply"[order;total;target]s=Ok(values,final)->
 exists out bucketed,
 values=[out]/\locals final=locals s/\(U out+U total<wordModulus)%Z/\
 Writes out 0(AguaLHoistCopyRows.rows(heap s)order(SourceHoistSort.order targets(List.length targets)))
  (heap bucketed)(heap final)/\HoistFrame(heap s)(heap final).
Proof.
 intros TargetOwned OrderOwned Count Targets Bound Run;destruct fuel as[|fuel].
 - destruct(@invoke_body AguaCheckerSourceProgram(exec AguaCheckerSourceProgram 0)"hoist_apply" AguaCheckerSourceFnINDEX
    [order;total;target]s values final checker_hoist_apply_lookup Run)as(signal & last & Body & Values & Final);discriminate.
 - destruct(checker_hoist_apply_stages fuel order total target s values final Run)
    as(heads & tails & next & out & first & second & third & allocated & zeroHead & cleared & bucketed & Values & Locals & First & Second & Third & Fourth & HeadZero & NextZero & Bucket & Emit).
   destruct(AguaLHoistApplyInitial.invocation AguaCheckerSourceProgram fuel "iw_alloc" "hoist_zero"
    (State(heap s)(localsInit[order;total;target]))first second third allocated zeroHead cleared
    target total heads tails next out targets checker_iw_alloc_lookup checker_hoist_zero_lookup
    TargetOwned Count Targets First Second Third Fourth HeadZero NextZero)
    as[Initial[NextOut[Small[Room Allocation]]]].
   destruct(AguaLHoistApplyPrefixFrame.invocation AguaCheckerSourceProgram fuel "iw_alloc" "hoist_zero"
    (State(heap s)(localsInit[order;total;target]))first second third allocated zeroHead cleared
    target total heads tails next out targets checker_iw_alloc_lookup checker_hoist_zero_lookup
    TargetOwned Count Targets First Second Third Fourth HeadZero NextZero)as[Prefix Frame].
   destruct(AguaLHoistApplyAllocate.invocation AguaCheckerSourceProgram fuel "iw_alloc"
    (State(heap s)(localsInit[order;total;target]))total heads first checker_iw_alloc_lookup First)as[Reserved Restored].
   assert(HeadOwned:(U order+U total<=U heads)%Z).
   { rewrite(AguaLHoistApplyAllocate.reserved_base _ _ _ _ Reserved);exact OrderOwned. }
   assert(Capacity:AguaLHoistEmissionFrame.Capacity(heap cleared)out(List.length targets)).
   { unfold AguaLHoistEmissionFrame.Capacity;rewrite <-Count;exact(conj Small Room). }
   destruct(AguaLHoistApplyOutput.trace(heap s)(heap cleared)(heap bucketed)(heap final)
    order target total heads tails next out targets Initial Bound Capacity HeadOwned ltac:(lia)Prefix Frame Bucket Emit)
    as[Written FinalFrame].
   exists out,bucketed;exact(conj Values(conj Locals(conj Small(conj Written FinalFrame)))).
Qed.
Theorem checker_hoist_apply_source_rows names levels lists graph fuel order total target targets declarations s values final:
 NameStores names(heap s)->UniverseListsObserved lists(heap s)->ExprObserved graph(heap s)->ParamReady(heap s)->
 OrderedRows levels(heap s)order declarations->List.length declarations=List.length targets->
 (U target+U total<=U(frontier(heap s)))%Z->(U order+U total<=U(frontier(heap s)))%Z->
 U total=Z.of_nat(List.length targets)->TargetArray(heap s)target targets->
 SourceHoistTargetBounds.TargetBelow(List.length targets)targets->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_apply"[order;total;target]s=Ok(values,final)->
 exists out,values=[out]/\locals final=locals s/\HoistFrame(heap s)(heap final)/\
 OrderedRows levels(heap final)out(fst(SourceHoistSort.applyHoist declarations targets)).
Proof.
 intros Names Lists Observed Parameters Rows Length TargetOwned OrderOwned Count Targets Bound Run.
 destruct(checker_hoist_apply_output fuel order total target targets s values final TargetOwned OrderOwned Count Targets Bound Run)
  as[out[bucketed[Values[Locals[Small[Written Frame]]]]]].
 exists out;split;[exact Values|split;[exact Locals|split;[exact Frame|]]].
 apply(AguaLHoistOutputRows.source_lifetime names levels lists graph(heap s)(heap bucketed)(heap final)
  order out declarations targets Frame Names Lists Observed Parameters Rows).
 - rewrite Length;exact Written.
 - rewrite Length,<-Count;lia.
Qed.
Print Assumptions checker_hoist_apply_output.
Print Assumptions checker_hoist_apply_source_rows.
'''.replace('PART',f'{index//32:03d}').replace('INDEX',f'{index:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistApplyOutput.v').write_text(text)
 print('Generated actual hoist_apply source output bridge; no compiler invoked.')
if __name__=='__main__':main()
