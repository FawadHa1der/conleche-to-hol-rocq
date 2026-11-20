#!/usr/bin/env python3
"""Connect the complete pinned line_rec invocation to the direct source loop."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Actual pinned line_rec returns the direct upstream line-loop endpoint
    with computed six-word payload and restored caller state. No invocation,
    reader output, endpoint or loop oracle is supplied. Source payload word
    representation and arena hydration remain separate obligations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontLineRecInvocation AguaLFrontLineRecResult
 AguaLFrontSourceLineFields AguaLFrontSourceLineValue AguaLFrontSourceSubEnd
 AguaCheckerFrontLineRecCalls AguaCheckerFrontLineRecComplete AguaCheckerSourceProgram ScanTypes ScanFastLineLoop.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontLineRecInvocation AguaLFrontLineRecResult
 AguaLFrontSourceLineFields AguaLFrontSourceLineValue AguaLFrontSourceSubEnd ScanTypes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_line_readers_source:checkerLineReaders=sourceLineReaders.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke checkerLineReaders sourceLineReaders lineRecValue checkerLineRecBudget.
Theorem checker_line_rec_source_endpoint m index:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 hd(W 0)(lineRecValue checkerLineReaders m index)=
 W(Z.of_nat(readerEnd(ScanFastLineLoop.scanLineLoop(frontInput m)(Z.to_nat(U index))true 0 0 LPAbsent))).
Proof. rewrite checker_line_readers_source;apply line_value_source. Qed.
Theorem checker_line_rec_source_complete fuel s index:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->(checkerLineRecBudget(heap s)<=fuel)%nat->
 exists values,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"line_rec"[index]s=Ok(values,s)/\
 List.length values=6%nat/\hd(W 0)values=
 W(Z.of_nat(readerEnd(ScanFastLineLoop.scanLineLoop(frontInput(heap s))(Z.to_nat(U index))true 0 0 LPAbsent))).
Proof.
 intros Size Enough;exists(lineRecValue checkerLineReaders(heap s)index);split.
 - apply checker_line_rec_complete;assumption.
 - split;[exact(proj1(checker_line_rec_result(heap s)index ltac:(lia)))|apply checker_line_rec_source_endpoint;lia].
Qed.
Theorem checker_line_rec_source_finite s index:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 exists values,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(checkerLineRecBudget(heap s)))"line_rec"[index]s=Ok(values,s)/\
 List.length values=6%nat/\hd(W 0)values=
 W(Z.of_nat(readerEnd(ScanFastLineLoop.scanLineLoop(frontInput(heap s))(Z.to_nat(U index))true 0 0 LPAbsent))).
Proof. intro Size;apply checker_line_rec_source_complete;[exact Size|apply Nat.le_refl]. Qed.
Print Assumptions checker_line_readers_source.
Print Assumptions checker_line_rec_source_finite.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned staged source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLineSource.v').write_text(TEXT)
 print('Generated complete pinned line_rec/direct source loop endpoint correspondence.')
if __name__=='__main__':main()
