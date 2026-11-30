#!/usr/bin/env python3
"""Append the actual inductive installation to both raw and rich frontend histories."""
import argparse
from pathlib import Path
from front_line_source_arena_checker import HEADER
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

From ConLeche Require Import AguaLFrontScratchClosed AguaLFrontInductiveValidationValue AguaLFrontSourceLineFields AguaLFrontInductiveLiveRow AguaLFrontInductiveUtf8Block AguaLFrontDeclUtf8Append AguaLFrontDeclAppendState AguaCheckerFrontInductiveApplyLive AguaCheckerFrontInductiveDLine AguaCheckerFrontInductiveApplyHistory ScanFastLineLoop AguaCheckerFrontInductiveDLineHistory
 AguaLFrontInductiveValidationValue AguaLFrontSourceLineFields AguaCheckerFrontWholeSource AguaCheckerByteFrame AguaCheckerFrontInductiveWholeLine AguaCheckerFrontInitializedScratch AguaLFrontScratchClosed.
Import AguaLFrontScratchClosed AguaLFrontInductiveValidationValue AguaLFrontSourceLineFields AguaLFrontInductiveLiveRow AguaLFrontInductiveUtf8Block AguaLFrontDeclUtf8Append AguaLFrontDeclAppendState.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_whole_line_flag names levels lists graph persistent scratch fuel s cursor types ctors recs ending returned final handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 readWord(heap s)(tier0 1)(W 1)=W 0->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->WorkSmall(heap s)70->WorkSmall(heap s)71->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(LRDecl(DRInd types ctors recs))ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)]/\locals final=locals s/\AguaL.bytes(heap final)243=AguaL.bytes(heap s)243/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\ParamReady(heap final)/\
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
 intros Ready State Flag Utf8 Size Small70 Small71 Enough Parsed Run.
 assert(Closed:nameScratchOpen names=false)by(eapply source_name_scratch_closed;[exact State|exact Flag]).
 destruct(checker_inductive_whole_line names levels lists graph persistent scratch fuel s cursor types ctors recs ending returned final
 handles nameHandles levelHandles raw rich Ready State Closed Utf8 Size Small70 Small71 Enough Parsed Run)
 as[Returned[Locals[Input Result]]].
 split;[exact Returned|split;[exact Locals|split;[exact Input|split;[|exact Result]]]].
 exact(checker_front_line_scratch_flag(Datatypes.S(Datatypes.S fuel))cursor s returned final Flag Run).
Qed.
Print Assumptions checker_inductive_whole_line_flag.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveWholeLineFlag.v').write_text(HEADER+TEXT)
 print('Generated actual inductive source-state append and owned physical declaration row.')
if __name__=='__main__':main()
