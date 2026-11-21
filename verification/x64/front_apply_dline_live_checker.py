#!/usr/bin/env python3
"""Connect the full direct source line to actual enclosing execution and final rich declaration arena."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax ScanTypes ScanCursorResult ScanFastLineLoop ExportC X64Words AguaL AguaLArenaMemory
 AguaLFrontInputList AguaLFrontSourceDeclLineReader AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom
 AguaLFrontDeclRoutingPayload AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontDeclUtf8Append
 AguaCheckerSourceProgram AguaCheckerFrontApplyDLine AguaCheckerFrontApplyDeclLiveComplete.
Import ListNotations ScanTypes ScanCursorResult X64Words AguaL AguaLArenaMemory AguaLFrontInputList
 AguaLFrontSourceDeclLineReader AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom
 AguaLFrontDeclRoutingPayload AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontDeclUtf8Append.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_dline_live names levels lists graph persistent scratch fuel s start record ending returned final
 handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Utf8State raw rich->Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->OrdinaryDeclaration record->
 ScanFastLineLoop.scanLineLoop(frontInput(heap s))start true 0 0 LPAbsent=Success(LRDecl record)ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S fuel))))"apply_dline"
 [W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W 0]/\ParamReady(heap final)/\exists declaration decoded index,
 ExportC.applyLine rich(LRDecl record)=inr(appendDeclaration rich decoded)/\
 Utf8State(appendDeclaration raw declaration)(appendDeclaration rich decoded)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles(appendDeclaration raw declaration)/\
 U index<1152921504606846976/\readWord(heap final)(tier0 67)(W 0)=add index(W 1)/\
 LiveDeclarationRow levels(heap final)index declaration.
Proof.
 intros Ready State Utf8 Size Ordinary Source Run.
 destruct(checker_apply_dline_source_calls(Datatypes.S(Datatypes.S fuel))s start record ending returned final Size Ordinary Source Run)
 as(Returned & kind & values & pushed & Kind & Payload & Apply).
 destruct(checker_apply_decl_live_complete names levels lists graph persistent scratch fuel s kind
 (nth 1 values(W 0))(nth 2 values(W 0))(nth 3 values(W 0))(nth 4 values(W 0))
 (nth 5 values(W 0))(nth 6 values(W 0))(nth 7 values(W 0))record pushed final
 handles nameHandles levelHandles raw rich Ready State Utf8 ltac:(lia)Kind Payload Apply)as[_ Result].
 split;[exact Returned|exact Result].
Qed.
Print Assumptions checker_apply_dline_live.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontApplyDLineLive.v').write_text(TEXT)
    print('Generated complete source declaration line to actual enclosing rich arena application.')
if __name__=='__main__':main()
