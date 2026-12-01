#!/usr/bin/env python3
"""Relate the original hoist_any decision to the exact source target list."""
import argparse
from pathlib import Path

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistAny AguaLHoistTargetArray SourceHoistTargets
 AguaCheckerSourceProgram AguaCheckerHoistAny.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistAny AguaLHoistTargetArray.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_any_source fuel base count target s values final:
 U count=Z.of_nat(List.length target)->TargetArray(heap s)base target->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_any"[base;count;W 0]s=Ok(values,final)->
 values=[anyWord(negb(SourceHoistTargets.empty target))]/\heap final=heap s/\locals final=locals s.
Proof.
 intros Count Cells Run.
 destruct(checker_hoist_any fuel base count s values final Run)as[flag[Values[Heap[Locals Meaning]]]].
 assert(Relation:flag=false<->SourceHoistTargets.empty target=true).
 { rewrite Meaning;symmetry;apply(empty_cells(heap s)base target count Count Cells). }
 assert(Flag:flag=negb(SourceHoistTargets.empty target)).
 { destruct flag;destruct(SourceHoistTargets.empty target);cbn in Relation|-*;intuition congruence. }
 rewrite <-Flag;auto.
Qed.
Print Assumptions checker_hoist_any_source.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistAnySource.v').write_text(text)
 print('Generated original source target-emptiness decision.')
if __name__=='__main__':main()
