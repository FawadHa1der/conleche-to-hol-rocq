#!/usr/bin/env python3
"""Extract the current source line from an accepted actual front_run loop."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** An accepted actual frontend loop cannot take a source-parse failure
    branch. Its real line counter is bounded by the input cursor, so the
    failure code cannot wrap to zero. No frontend arena invariant is needed
    for this rejection argument. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontRunCode
 AguaLFrontRunIteration AguaLFrontRunCounterBound AguaLFrontAllFileRecord AguaLFrontAllFileTotal
 AguaLArenaHandleBitOps AguaCheckerSourceProgram AguaCheckerFrontLineRecCalls AguaCheckerFrontLineRecComplete
 AguaCheckerFrontLineAcceptedSource ScanTypes ScanCursorResult ScanFastLineNatural.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontRunCode AguaLFrontRunIteration
 AguaLFrontRunCounterBound AguaLFrontAllFileRecord AguaLFrontAllFileTotal AguaLArenaHandleBitOps ScanTypes ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add checkerLineRecBudget frontRunIteration.
Theorem checker_front_run_iteration_source fuel s signal final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 U(locals s 3)<=U(locals s 0)->U(locals s 0)<Z.of_nat(List.length(AguaL.bytes(heap s)243))->
 exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S fuel)))(frontRunLoop "front_line")s=Ok(signal,final)->
 (signal=Normal\/signal=Returned[W 0])->
 exists record ending,ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U(locals s 0)))=
 Success(allFileScanLine record)ending.
Proof.
 intros Size Enough Counter Inside Run Accepted.
 destruct(ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U(locals s 0))))as[line ending|tag position]eqn:Parse.
 - destruct(line_represented line)as[record Line];exists record,ending;rewrite Line;reflexivity.
 - pose proof(checker_front_line_source_failure fuel(locals s 0)s tag position Size Enough Parse)as Call.
   pose proof(rejected_iteration AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"s s Call)as Body.
   rewrite front_run_loop_unfold in Run.
   rewrite word_constant_value in Run by lia;rewrite(proj2(Z.ltb_lt _ _)Inside)in Run.
   rewrite Body in Run;cbn[bind]in Run.
   injection Run as Signal Final;subst signal.
   destruct(increment_bounded(locals s 3)(locals s 0)(Z.of_nat(List.length(AguaL.bytes(heap s)243)))Counter Inside ltac:(lia))as[_ Nonzero].
   destruct Accepted as[Impossible|Zero];[discriminate|].
   exfalso;apply Nonzero.
   exact(f_equal(fun result=>match result with Returned values=>hd(W 0)values|_=>W 0 end)Zero).
Qed.
Print Assumptions checker_front_run_iteration_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned staged source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontRunAcceptedLine.v').write_text(TEXT)
 print('Generated source extraction from accepted actual loop iteration; not compiled.')
if __name__=='__main__':main()
