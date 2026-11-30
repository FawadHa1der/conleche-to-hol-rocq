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

From ConLeche Require Import AguaLFrontInductiveLiveRow AguaLFrontInductiveUtf8Block AguaLFrontDeclUtf8Append AguaLFrontDeclAppendState AguaCheckerFrontInductiveApplyLive.
Import AguaLFrontInductiveLiveRow AguaLFrontInductiveUtf8Block AguaLFrontDeclUtf8Append AguaLFrontDeclAppendState.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_apply_history names levels lists graph persistent scratch fuel s start types ctors recs ending returned final handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 nameScratchOpen names=false->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkSmall(heap s)70->WorkSmall(heap s)71->
 ScanCursorIndDecl.scanIndDecl(frontInput(heap s))start=Success(DRInd types ctors recs)ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_ind"[W(Z.of_nat start)]s=Ok(returned,final)->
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
 destruct(checker_inductive_apply_live names levels lists graph persistent scratch fuel s start types ctors recs ending returned final handles nameHandles levelHandles raw rich
 Ready State Closed Utf8 Size Small70 Small71 Parsed Run)
 as[Returned[Locals[FinalReady[FinalState[Growth[Prefix(infos&row&lower&Source&Length&Row&Small&Header&Meaning&Old)]]]]]].
 destruct(accepted_inductive_raw raw rich types ctors recs(DeclInd infos(firstTypeParams types))Utf8 Source)as[declaration[Raw Decode]].
 split;[exact Returned|split;[exact Locals|split;[exact FinalReady|split;[exact Growth|split;[exact Prefix|]]]]].
 exists declaration,infos,row,lower;split;[apply append_declaration_rich;exact Raw|split;[apply append_declaration_rich;exact Source|split]].
 - apply append_declaration_utf8;assumption.
 - split;[apply ten_source_declaration_append;exact FinalState|split;[exact Length|split;[exact Row|split;[exact Small|split;[exact Header|split;assumption]]]]].
Qed.
Print Assumptions checker_inductive_apply_history.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveApplyHistory.v').write_text(TEXT)
 print('Generated actual inductive source-state append and owned physical declaration row.')
if __name__=='__main__':main()
