#!/usr/bin/env python3
"""Preserve the complete old declaration arena through direct source declaration dispatch."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend ScanTypes ScanCursorResult ScanFastLineLoop X64Words AguaL AguaLArenaMemory
 AguaLFrontInputList AguaLFrontSourceDeclLineReader AguaLFrontTenSourceState AguaLFrontParamPutRoom
 AguaLFrontDeclRoutingPayload AguaLFrontFullDeclarationArena AguaCheckerSourceProgram AguaCheckerFrontApplyDLine
 AguaCheckerFrontApplyDeclFullHistory.
Import ListNotations ScanTypes ScanCursorResult X64Words AguaL AguaLArenaMemory AguaLFrontInputList
 AguaLFrontSourceDeclLineReader AguaLFrontTenSourceState AguaLFrontParamPutRoom
 AguaLFrontDeclRoutingPayload AguaLFrontFullDeclarationArena.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_dline_full_history names levels lists graph persistent scratch fuel s start record ending returned final
 handles nameHandles levelHandles raw:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->OrdinaryDeclaration record->
 ScanFastLineLoop.scanLineLoop(frontInput(heap s))start true 0 0 LPAbsent=Success(LRDecl record)ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S fuel))))"apply_dline"
 [W(Z.of_nat start)]s=Ok(returned,final)->
 FullDeclarationRowsPreserved levels(heap s)(heap final)/\U(fullDeclarationCount(heap final))=U(fullDeclarationCount(heap s))+1.
Proof.
 intros Ready State Size Ordinary Source Run.
 destruct(checker_apply_dline_source_calls(Datatypes.S(Datatypes.S fuel))s start record ending returned final Size Ordinary Source Run)
 as(Returned & kind & values & pushed & Kind & Payload & Apply).
 exact(checker_apply_decl_full_history names levels lists graph persistent scratch fuel s(ordinaryTag kind)
 (nth 1 values(W 0))(nth 2 values(W 0))(nth 3 values(W 0))(nth 4 values(W 0))
 (nth 5 values(W 0))(nth 6 values(W 0))(nth 7 values(W 0))pushed final
 handles nameHandles levelHandles raw Ready State Apply).
Qed.
Print Assumptions checker_apply_dline_full_history.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontApplyDLineFullHistory.v').write_text(TEXT)
 print('Generated direct declaration source dispatch preservation of prior live rows.')
if __name__=='__main__':main()
