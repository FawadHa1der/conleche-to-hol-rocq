#!/usr/bin/env python3
"""Compose actual allocation/zeroing, bucket construction and emission calls."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_apply')
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLAllocationFrame AguaLHoistTargetArray
 SourceHoistTargetBounds AguaLHoistBucketState AguaLHoistEmitLoop AguaLRuntimeSelectedReturn
 AguaCheckerHoistApplyInitial AguaCheckerHoistBucketSource AguaCheckerHoistEmitLoop
 AguaCheckerSourceProgram AguaCheckerSourcePartPART.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLAllocationFrame AguaLHoistTargetArray
 AguaLHoistBucketState AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_hoist_apply_suffix:checkerHoistApplyAfterZero=
 Seq(Call[7%nat]"hoist_bucket"[Var 2;Var 1;Var 3;Var 4;Var 5;Const(W 0)])
 (Seq(Call[7%nat]"hoist_emit"[Var 0;Var 1;Var 2;Var 3;Var 5;Var 6;Const(W 0);Const(W 0)])(Return[Var 6])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerHoistApplyAfterZero.
Theorem checker_hoist_apply_tail fuel order total target heads tails next out targets s signal final:
 BucketState(heap s)target heads tails next total targets 0->
 SourceHoistTargetBounds.TargetBelow(List.length targets)targets->
 checkerHoistApplyLocals s order total target heads tails next out->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerHoistApplyAfterZero s=Ok(signal,final)->
 signal=Returned[out]/\exists bucketed,
 BucketState(heap bucketed)target heads tails next total targets(List.length targets)/\
 AguaLHoistEmitLoop.EmitRun order total target heads next out(W 0)(W 0)(heap bucketed)(heap final).
Proof.
 intros Initial Bound Registers Run;destruct Registers as[Order[Total[Target[Heads[Tails[Next Out]]]]]].
 rewrite checker_hoist_apply_suffix in Run.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[7%nat]"hoist_bucket"
  [Var 2;Var 1;Var 3;Var 4;Var 5;Const(W 0)]_ s[target;total;heads;tails;next;W 0]signal final
  ltac:(cbn[evalArgs evalE bind];rewrite Target,Total,Heads,Tails,Next;reflexivity)Run)
  as[bucketValues[bucketed[Bucket Tail]]].
 destruct(checker_hoist_bucket_source fuel target total heads tails next targets s bucketValues bucketed Initial Bound Bucket)
  as[BucketValues[BucketLocals[BucketFrame Meaning]]];subst bucketValues;cbn[setLocs]in Tail.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[7%nat]"hoist_emit"
  [Var 0;Var 1;Var 2;Var 3;Var 5;Var 6;Const(W 0);Const(W 0)]_(setLoc bucketed 7(W 0))
  [order;total;target;heads;next;out;W 0;W 0]signal final
  ltac:(cbn[evalArgs evalE bind setLoc locals];rewrite BucketLocals,Order,Total,Target,Heads,Next,Out;reflexivity)Tail)
  as[emitValues[emitted[Emit Return]]].
 destruct(checker_hoist_emit_trace fuel order total target heads next out(W 0)(W 0)(setLoc bucketed 7(W 0))emitValues emitted Emit)
  as[EmitValues[EmitLocals Trace]];subst emitValues.
 cbn[step evalArgs evalE bind setLocs setLoc locals hd tl Nat.eqb]in Return.
 rewrite EmitLocals in Return;cbn[setLoc locals]in Return;rewrite BucketLocals,Out in Return.
 injection Return as Signal Final;subst signal final;split;[reflexivity|exists bucketed;split;[exact Meaning|exact Trace]].
Qed.
Theorem checker_hoist_apply_trace fuel order total target targets s values final:
 (U target+U total<=U(frontier(heap s)))%Z->U total=Z.of_nat(List.length targets)->TargetArray(heap s)target targets->
 SourceHoistTargetBounds.TargetBelow(List.length targets)targets->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_apply"[order;total;target]s=Ok(values,final)->
 exists heads tails next out bucketed,
 values=[out]/\locals final=locals s/\
 BucketState(heap bucketed)target heads tails next total targets(List.length targets)/\
 AguaLHoistEmitLoop.EmitRun order total target heads next out(W 0)(W 0)(heap bucketed)(heap final).
Proof.
 intros Owned Count Targets Bound Run.
 destruct(@invoke_body AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_apply" AguaCheckerSourceFnINDEX
  [order;total;target]s values final checker_hoist_apply_lookup Run)as(signal & last & Body & Values & Final).
 destruct fuel as[|fuel];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(body AguaCheckerSourceFnINDEX)
  (State(heap s)(localsInit[order;total;target]))=Ok(signal,last))in Body.
 destruct(checker_hoist_apply_initial fuel order total target targets(State(heap s)(localsInit[order;total;target]))signal last
  Owned Count Targets eq_refl eq_refl eq_refl Body)
  as[heads[tails[next[out[cleared[Initial[NextOut[Small[Room[Registers Tail]]]]]]]]]].
 assert(Registers7:checkerHoistApplyLocals(setLoc cleared 7(W 0))order total target heads tails next out).
 { unfold checkerHoistApplyLocals in *;cbn[setLoc locals];exact Registers. }
 destruct(checker_hoist_apply_tail fuel order total target heads tails next out targets(setLoc cleared 7(W 0))signal last
  Initial Bound Registers7 Tail)as[Signal[bucketed[Meaning Trace]]];subst signal.
 exists heads,tails,next,out,bucketed;cbn[retVal]in Values.
 split;[exact Values|split;[rewrite Final;reflexivity|split;[exact Meaning|rewrite Final;exact Trace]]].
Qed.
Print Assumptions checker_hoist_apply_tail.
Print Assumptions checker_hoist_apply_trace.
'''.replace('PART',f'{index//32:03d}').replace('INDEX',f'{index:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistApplyTrace.v').write_text(text)
 print('Generated original hoist_apply initialization/bucket/emission trace composition; no compiler invoked.')
if __name__=='__main__':main()
