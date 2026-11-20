#!/usr/bin/env python3
"""Connect every retained actual line payload to its direct upstream source value."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Complete actual line_rec invocation with exact source endpoint and
    retained payload denotation. Numerals use the real NONE sentinel; strings
    and lists carry proved source-read provenance. No reader/run oracle is
    supplied. Arena hydration and apply_dline remain separate stages. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontLineRecInvocation AguaLFrontLineRecResult
 AguaLFrontSourceLineFields AguaLFrontNatSpanLineValuePayload AguaLFrontNatSpanLineResultPayload AguaLFrontSourceSubEnd
 AguaCheckerFrontLineRecCalls AguaCheckerFrontLineRecComplete AguaCheckerFrontLineSource AguaCheckerSourceProgram ScanTypes ScanFastLineLoop.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontLineRecInvocation AguaLFrontLineRecResult
 AguaLFrontSourceLineFields AguaLFrontNatSpanLineValuePayload AguaLFrontNatSpanLineResultPayload AguaLFrontSourceSubEnd ScanTypes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke checkerLineReaders sourceLineReaders lineRecValue checkerLineRecBudget.
Theorem checker_line_rec_natspan_payload m index:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 NatSpanResultPayload m(ScanFastLineLoop.scanLineLoop(frontInput m)(Z.to_nat(U index))true 0 0 LPAbsent)
 (lineRecValue checkerLineReaders m index).
Proof. rewrite checker_line_readers_source;apply natspan_line_value_payload. Qed.
Theorem checker_line_rec_natspan_payload_complete fuel s index:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->(checkerLineRecBudget(heap s)<=fuel)%nat->
 exists values,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"line_rec"[index]s=Ok(values,s)/\
 List.length values=6%nat/\hd(W 0)values=
 W(Z.of_nat(readerEnd(ScanFastLineLoop.scanLineLoop(frontInput(heap s))(Z.to_nat(U index))true 0 0 LPAbsent)))/\
 NatSpanResultPayload(heap s)(ScanFastLineLoop.scanLineLoop(frontInput(heap s))(Z.to_nat(U index))true 0 0 LPAbsent)values.
Proof.
 intros Size Enough;exists(lineRecValue checkerLineReaders(heap s)index);split.
 - apply checker_line_rec_complete;assumption.
 - split;[exact(proj1(checker_line_rec_result(heap s)index ltac:(lia)))|].
   split;[apply checker_line_rec_source_endpoint;lia|apply checker_line_rec_natspan_payload;lia].
Qed.
Theorem checker_line_rec_natspan_payload_finite s index:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 exists values,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(checkerLineRecBudget(heap s)))"line_rec"[index]s=Ok(values,s)/\
 List.length values=6%nat/\hd(W 0)values=
 W(Z.of_nat(readerEnd(ScanFastLineLoop.scanLineLoop(frontInput(heap s))(Z.to_nat(U index))true 0 0 LPAbsent)))/\
 NatSpanResultPayload(heap s)(ScanFastLineLoop.scanLineLoop(frontInput(heap s))(Z.to_nat(U index))true 0 0 LPAbsent)values.
Proof. intro Size;apply checker_line_rec_natspan_payload_complete;[exact Size|apply Nat.le_refl]. Qed.
Print Assumptions checker_line_rec_natspan_payload_finite.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned staged source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontNatSpanPayload.v').write_text(TEXT)
 print('Generated complete pinned line_rec/direct source payload correspondence.')
if __name__=='__main__':main()
