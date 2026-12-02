#!/usr/bin/env python3
"""Extract the complete literal hoist_apply stage execution without assuming semantic output."""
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
 SourceHoistTargetBounds AguaLHoistBucketState AguaLHoistBucketLoop AguaLHoistEmitLoop AguaLRuntimeSelectedReturn
 AguaCheckerHoistApplyInitial AguaCheckerHoistApplyTrace AguaCheckerHoistBucketLoop AguaCheckerHoistEmitLoop
 AguaCheckerSourceProgram AguaCheckerSourcePartPART.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLAllocationFrame AguaLHoistTargetArray
 AguaLHoistBucketState AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerHoistApplyAfterZero.
Theorem checker_hoist_apply_tail_runs fuel order total target heads tails next out s signal final:
 checkerHoistApplyLocals s order total target heads tails next out->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerHoistApplyAfterZero s=Ok(signal,final)->
 signal=Returned[out]/\exists bucketed,
 AguaLHoistBucketLoop.BucketRun target total heads tails next(W 0)(heap s)(heap bucketed)/\
 AguaLHoistEmitLoop.EmitRun order total target heads next out(W 0)(W 0)(heap bucketed)(heap final).
Proof.
 intros Registers Run;destruct Registers as[Order[Total[Target[Heads[Tails[Next Out]]]]]].
 rewrite checker_hoist_apply_suffix in Run.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[7%nat]"hoist_bucket"
  [Var 2;Var 1;Var 3;Var 4;Var 5;Const(W 0)]_ s[target;total;heads;tails;next;W 0]signal final
  ltac:(cbn[evalArgs evalE bind];rewrite Target,Total,Heads,Tails,Next;reflexivity)Run)
  as[bucketValues[bucketed[Bucket Tail]]].
 destruct(checker_hoist_bucket_trace fuel target total heads tails next(W 0)s bucketValues bucketed Bucket)
  as[BucketValues[BucketLocals BucketTrace]];subst bucketValues;cbn[setLocs]in Tail.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[7%nat]"hoist_emit"
  [Var 0;Var 1;Var 2;Var 3;Var 5;Var 6;Const(W 0);Const(W 0)]_(setLoc bucketed 7(W 0))
  [order;total;target;heads;next;out;W 0;W 0]signal final
  ltac:(cbn[evalArgs evalE bind setLoc locals];rewrite BucketLocals,Order,Total,Target,Heads,Next,Out;reflexivity)Tail)
  as[emitValues[emitted[Emit Return]]].
 destruct(checker_hoist_emit_trace fuel order total target heads next out(W 0)(W 0)(setLoc bucketed 7(W 0))emitValues emitted Emit)
  as[EmitValues[EmitLocals Trace]];subst emitValues.
 cbn[step evalArgs evalE bind setLocs setLoc locals hd tl Nat.eqb]in Return.
 rewrite EmitLocals in Return;cbn[setLoc locals]in Return;rewrite BucketLocals,Out in Return.
 injection Return as Signal Final;subst signal final;split;[reflexivity|exists bucketed;split;[exact BucketTrace|exact Trace]].
Qed.
Theorem checker_hoist_apply_stages fuel order total target s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"hoist_apply"[order;total;target]s=Ok(values,final)->
 exists heads tails next out first second third allocated zeroHead cleared bucketed,
 values=[out]/\locals final=locals s/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"iw_alloc"[total]
  (State(heap s)(localsInit[order;total;target]))=Ok([heads],first)/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"iw_alloc"[total](setLoc first 3 heads)=Ok([tails],second)/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"iw_alloc"[total](setLoc second 4 tails)=Ok([next],third)/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"iw_alloc"[total](setLoc third 5 next)=Ok([out],allocated)/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_zero"[heads;total;W 0](setLoc allocated 6 out)=Ok([W 0],zeroHead)/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_zero"[next;total;W 0](setLoc zeroHead 7(W 0))=Ok([W 0],cleared)/\
 AguaLHoistBucketLoop.BucketRun target total heads tails next(W 0)(heap cleared)(heap bucketed)/\
 AguaLHoistEmitLoop.EmitRun order total target heads next out(W 0)(W 0)(heap bucketed)(heap final).
Proof.
 intro Run.
 destruct(@invoke_body AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"hoist_apply" AguaCheckerSourceFnINDEX
  [order;total;target]s values final checker_hoist_apply_lookup Run)as(signal & last & Body & Values & Final).
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(body AguaCheckerSourceFnINDEX)
  (State(heap s)(localsInit[order;total;target]))=Ok(signal,last))in Body.
 destruct(checker_hoist_apply_prefix_trace fuel order total target(State(heap s)(localsInit[order;total;target]))signal last
  eq_refl eq_refl eq_refl Body)
  as(heads & tails & next & out & first & second & third & allocated & zeroHead & cleared & First & Second & Third & Fourth & HeadZero & NextZero & Registers & Tail).
 assert(Registers7:checkerHoistApplyLocals(setLoc cleared 7(W 0))order total target heads tails next out).
 { unfold checkerHoistApplyLocals in *;cbn[setLoc locals];exact Registers. }
 destruct(checker_hoist_apply_tail_runs fuel order total target heads tails next out(setLoc cleared 7(W 0))signal last Registers7 Tail)
  as[Signal[bucketed[Bucket Emit]]];subst signal;cbn[retVal]in Values.
 exists heads,tails,next,out,first,second,third,allocated,zeroHead,cleared,bucketed.
 split;[exact Values|split;[rewrite Final;reflexivity|]].
 split;[exact First|split;[exact Second|split;[exact Third|split;[exact Fourth|split;[exact HeadZero|split;[exact NextZero|split;[exact Bucket|rewrite Final;exact Emit]]]]]]].
Qed.
Print Assumptions checker_hoist_apply_tail_runs.
Print Assumptions checker_hoist_apply_stages.
'''.replace('PART',f'{index//32:03d}').replace('INDEX',f'{index:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistApplyStages.v').write_text(text)
 print('Generated exact original hoist_apply stage trace; no compiler invoked.')
if __name__=='__main__':main()
