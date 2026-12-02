#!/usr/bin/env python3
"""Match the original final hoist branch to exact source target emptiness."""
import argparse
from pathlib import Path
TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import SourceHoistTargets X64Words AguaL AguaLStage AguaLArenaMemory AguaLHoistAny
 AguaLHoistNoteState AguaLHoistOperationState AguaLRuntimeSelectedReturn AguaCheckerReservedNameValues
 AguaCheckerHoistAnySource AguaCheckerHoistEntryTargets AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLHoistAny AguaLHoistNoteState AguaLHoistOperationState AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_hoist_decision_definition:checkerHoistAfterScan=
 Seq(Call[5%nat]"hoist_any"[Var 3;Var 1;Const(W 0)])
 (Seq(Ite(Compare Eq(Var 5)(Const(W 0)))(Return[Var 0])Skip)
 (Seq(Call[6%nat]"hoist_apply"[Var 0;Var 1;Var 3])(Return[Var 6]))).
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W eqb checkerHoistAfterScan.
Theorem checker_hoist_decision names levels lists graph nameTable order target stack total declarations sourceIndex targets table seen
 fuel s signal final:
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack total declarations sourceIndex targets table seen(heap s)->
 locals s 0%nat=order->locals s 1%nat=total->locals s 3%nat=target->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerHoistAfterScan s=Ok(signal,final)->
 (SourceHoistTargets.empty targets=true/\signal=Returned[order]/\heap final=heap s)\/
 (SourceHoistTargets.empty targets=false/\exists decision applied applyValues,
  heap decision=heap s/\
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_apply"[order;total;target]decision=Ok(applyValues,applied)/\
  signal=Returned[hd(W 0)applyValues]/\heap final=heap applied).
Proof.
 intros State Order Total Target Run;rewrite checker_hoist_decision_definition in Run.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[5%nat]"hoist_any"[Var 3;Var 1;Const(W 0)]_
  s[target;total;W 0]signal final ltac:(cbn[evalArgs evalE bind];rewrite Target,Total;reflexivity)Run)
  as[anyValues[decision[Any Tail]]].
 pose proof(retained_note _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ State)as Note.
 destruct(checker_hoist_any_source fuel target total targets s anyValues decision(state_total _ _ _ _ _ _ _ Note)(state_targets _ _ _ _ _ _ _ Note)Any)
  as[AnyValues[Heap Locals]];subst anyValues;cbn[setLocs]in Tail.
 destruct(SourceHoistTargets.empty targets)eqn:Empty.
 - cbn[negb anyWord]in Tail.
   destruct(runtime_immediate_return AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(Compare Eq(Var 5)(Const(W 0)))[Var 0]_
    (setLoc decision 5(W 0))[order]signal final
    ltac:(cbn[evalC evalE evalCmp bind setLoc locals];rewrite eqb_refl;reflexivity)
    ltac:(cbn[evalArgs evalE bind setLoc locals];rewrite Locals,Order;reflexivity)Tail)as[Signal Final].
   left;split;[reflexivity|split;[exact Signal|rewrite Final;exact Heap]].
 - cbn[negb anyWord]in Tail.
   assert(Selected:evalC(Compare Eq(Var 5)(Const(W 0)))(setLoc decision 5(W 1))=Ok false).
   { cbn[evalC evalE evalCmp bind setLoc locals];change(eqb(W 1)(W 0))with false;reflexivity. }
   pose proof(runtime_skip_branch AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(Compare Eq(Var 5)(Const(W 0)))(Return[Var 0])_
    (setLoc decision 5(W 1))signal final Selected Tail)as ApplyTail.
   destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[6%nat]"hoist_apply"[Var 0;Var 1;Var 3]_
    (setLoc decision 5(W 1))[order;total;target]signal final
    ltac:(cbn[evalArgs evalE bind setLoc locals];rewrite Locals,Order,Total,Target;reflexivity)ApplyTail)
    as[applyValues[applied[Apply Return]]].
   cbn[step evalArgs evalE bind setLocs setLoc locals hd tl Nat.eqb]in Return.
   injection Return as Signal Final;subst signal final;right;split;[reflexivity|].
   exists(setLoc decision 5(W 1)),applied,applyValues;split;[exact Heap|split;[exact Apply|split;reflexivity]].
Qed.
Print Assumptions checker_hoist_decision.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistDecision.v').write_text(TEXT)
 print('Generated exact source target-emptiness decision and actual remaining apply call; no compiler invoked.')
if __name__=='__main__':main()
