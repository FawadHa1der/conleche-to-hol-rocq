#!/usr/bin/env python3
"""Append the actual inductive installation to both raw and rich frontend histories."""
import argparse
from pathlib import Path
TEXT=r'''

From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaMemory
 AguaLArenaNameGraph AguaLWordStoreFrame AguaLRuntimeSelectedReturn AguaLFrontInputList ScanCursorResult ScanCursorIndDecl
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontInductiveUtf8Validation AguaLFrontInductiveWorkCode
 AguaLFrontInductiveScratchState AguaLFrontInductiveBlockReadback AguaLFrontInductiveBlockAllLimits
 AguaLFrontInductiveTypeCheckSource AguaLFrontInductiveOrderResult AguaLFrontInductiveInstallState AguaLFrontInductiveApplyCode AguaLFrontInductiveApplyFrame
 AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontInductiveRowMeaning AguaLFrontDeclPushGeometry
 AguaCheckerSourceProgram  AguaCheckerFrontInductiveFieldsReady AguaCheckerFrontInductiveValidation AguaCheckerFrontInductiveValidationFrame AguaCheckerFrontInductiveInstallCompleteLive.
Import ListNotations ScanTypes X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaMemory AguaLArenaNameGraph AguaLWordStoreFrame AguaLRuntimeSelectedReturn
 AguaLFrontInputList ScanCursorResult AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontInductiveUtf8Validation AguaLFrontInductiveWorkCode
 AguaLFrontInductiveScratchState AguaLFrontInductiveBlockReadback AguaLFrontInductiveBlockAllLimits
 AguaLFrontInductiveTypeCheckSource AguaLFrontInductiveOrderResult AguaLFrontInductiveInstallState AguaLFrontInductiveApplyCode AguaLFrontInductiveApplyFrame
 AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontInductiveRowMeaning AguaLFrontDeclPushGeometry.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.

From ConLeche Require Import AguaLFrontInductiveLiveRow AguaLFrontInductiveUtf8Block AguaLFrontDeclUtf8Append AguaLFrontDeclAppendState AguaCheckerFrontInductiveApplyLive AguaCheckerFrontInductiveDLine AguaCheckerFrontInductiveApplyHistory ScanFastLineLoop.
Import AguaLFrontInductiveLiveRow AguaLFrontInductiveUtf8Block AguaLFrontDeclUtf8Append AguaLFrontDeclAppendState.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_dline_history names levels lists graph persistent scratch fuel s start types ctors recs ending returned final handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 nameScratchOpen names=false->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->WorkSmall(heap s)70->WorkSmall(heap s)71->
 ScanFastLineLoop.scanLineLoop(frontInput(heap s))start true 0 0 LPAbsent=Success(LRDecl(DRInd types ctors recs))ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_dline"[W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\ParamReady(heap final)/\
 U(readWord(heap s)(tier0 68)(W 0))<=U(readWord(heap final)(tier0 68)(W 0))/\
 ParamPrefix(heap s)(heap final)(readWord(heap s)(tier0 68)(W 0))/\
 exists declaration infos row lower,
 ExportC.applyLine raw(LRDecl(DRInd types ctors recs))=inr(appendDeclaration raw declaration)/\
 ExportC.applyLine rich(LRDecl(DRInd types ctors recs))=inr(appendDeclaration rich(DeclInd infos(firstTypeParams types)))/\
 Utf8State(appendDeclaration raw declaration)(appendDeclaration rich(DeclInd infos(firstTypeParams types)))/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles(appendDeclaration raw declaration)/\
 List.length infos=(List.length types+List.length ctors+List.length recs)%nat/\
 ld64(heap s)(tier0 67)(W 0)=Ok row/\U row<1152921504606846976/\readWord(heap final)(tier0 67)(W 0)=add row(W 1)/\
 LivePermanentIndRow levels(heap final)row lower infos(firstTypeParams types)/\
 (forall old field,U old<U row->0<=field<8->readWord(heap final)(tier0 67)(declField old field)=readWord(heap s)(tier0 67)(declField old field)).
Proof.
 intros Ready State Closed Utf8 Size Small70 Small71 Parsed Run.
 destruct(checker_inductive_dline_calls fuel s start types ctors recs ending returned final Size Parsed Run)
 as[Returned[index[endpoint[pushed[Source Apply]]]]].
 pose proof(checker_inductive_apply_history names levels lists graph persistent scratch fuel s index types ctors recs endpoint pushed final
 handles nameHandles levelHandles raw rich Ready State Closed Utf8 ltac:(lia)Small70 Small71 Source Apply)as History.
 destruct History as[_ History];split;assumption.
Qed.
Print Assumptions checker_inductive_dline_history.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveDLineHistory.v').write_text(TEXT)
 print('Generated actual inductive source-state append and owned physical declaration row.')
if __name__=='__main__':main()
