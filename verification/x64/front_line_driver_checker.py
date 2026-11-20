#!/usr/bin/env python3
"""Connect the full actual front_line driver to its constructed record parser."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Complete pinned front_line control and computed parser calls.
    Every selected application is an actual call; errors are propagated.
    No successful parser or child invocation is a premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontLineInvocationRun
 AguaLFrontLineRecInvocation AguaCheckerSourceProgram AguaCheckerFrontLineAbort
 AguaCheckerFrontDecimalLeaves AguaCheckerFrontLineRecCalls AguaCheckerFrontLineRecComplete.
Import ListNotations X64Words AguaL AguaLFrontLineInvocationRun AguaLFrontLineRecInvocation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke checkerLineReaders lineRecValue checkerLineRecBudget.
Theorem checker_front_line_run fuel index s:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[index]s=
 frontLineRun (lineRecValue checkerLineReaders) AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))
 "apply_dline" "apply_rec" "apply_expr" index s.
Proof.
 intros Size Enough;apply front_line_invocation_run with(skipName:="skip_ws")(lineName:="line_rec");
 [exact checker_front_line_lookup|exact checker_skip_ws_lookup|].
 intros t cursor Heap;rewrite <-Heap;apply checker_line_rec_complete;rewrite Heap;assumption.
Qed.
Print Assumptions checker_front_line_run.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 (a.output/'AguaCheckerFrontLineDriver.v').write_text(TEXT)
 print('Generated complete actual front_line driver with constructed parser calls.')
if __name__=='__main__':main()
