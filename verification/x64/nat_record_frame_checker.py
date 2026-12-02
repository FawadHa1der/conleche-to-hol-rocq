#!/usr/bin/env python3
"""Derive the original nat_op_record allocation frame from its actual calls."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    text = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLAllocationFrame AguaLNatRecordTail
 AguaLNatRecordTailFrame AguaCheckerNatOpNames AguaCheckerNatDivModNames AguaCheckerNatOpNamesAllocation
 AguaCheckerNatDivModNamesAllocation AguaCheckerSliceHas AguaCheckerNatRecordEntry AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLAllocationFrame.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add readWord.
Theorem checker_nat_record_allocation fuel query s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_record"[query]s=Ok(values,final)->
 AllocationFrame(heap s)(heap final).
Proof.
 intro Run;destruct(@invoke_body AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_record"
  (FunDecl 1 7 checkerNatRecordBody)[query]s values final checker_nat_record_lookup Run)
  as[signal[last[Body[Values Final]]]].
 destruct fuel as[|fuel];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerNatRecordBody
  (State(heap s)(localsInit[query]))=Ok(signal,last))in Body.
 cbn[checkerNatRecordBody step evalArgs bind]in Body.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_div_mod_names"[]
  (State(heap s)(localsInit[query])))as[[returned middle1]|failure]eqn:First;cbn[bind]in Body;[|discriminate].
 pose proof(checker_nat_div_mod_names_allocation fuel(State(heap s)(localsInit[query]))returned middle1 First)as FirstFrame.
 destruct(checker_nat_div_mod_names_execution fuel(State(heap s)(localsInit[query]))returned middle1 First)
  as(first & FirstValues & FirstLocals & FirstBase & FirstCapacity & FirstRoom & FirstHeader & FirstWritten).
 subst returned;destruct middle1 as[m1 l1];cbn[heap locals]in FirstLocals,FirstFrame;subst l1.
 match type of Body with
 |context[invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_names"[]?start]=>
  destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_names"[]start)
   as[[returned middle2]|failure]eqn:Second;cbn[bind]in Body;[|discriminate];
  pose proof(checker_nat_op_names_allocation fuel start returned middle2 Second)as SecondFrame;
  destruct(checker_nat_op_names_execution fuel start returned middle2 Second)
   as(second & SecondValues & SecondLocals & SecondBase & SecondCapacity & SecondRoom & SecondHeader & SecondWritten)
 end.
 subst returned;destruct middle2 as[m2 l2];cbn[heap locals setLocs setLoc hd tl]in SecondLocals,SecondFrame;subst l2.
 pose proof(AguaLNatRecordTailFrame.execution AguaCheckerSourceProgram fuel "slice_has"
  (checkerNatRecordState query m2 first second)signal last checker_slice_has_lookup Body)as Heap.
 change(heap last=m2)in Heap;subst final;cbn[heap];rewrite Heap.
 exact(AguaLAllocationFrame.trans(heap s)m1 m2 FirstFrame SecondFrame).
Qed.
Print Assumptions checker_nat_record_allocation.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerNatRecordAllocation.v').write_text(text)
    print('Generated original record allocation frame; no compiler invoked.')


if __name__ == '__main__':
    main()
