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

From ConLeche Require Import AguaLFrontInductiveValidationValue AguaLFrontSourceLineFields AguaLFrontInductiveLiveRow AguaLFrontInductiveUtf8Block AguaLFrontDeclUtf8Append AguaLFrontDeclAppendState AguaCheckerFrontInductiveApplyLive AguaCheckerFrontInductiveDLine AguaCheckerFrontInductiveApplyHistory ScanFastLineLoop AguaCheckerFrontInductiveDLineHistory
 AguaLFrontInductiveValidationValue AguaLFrontSourceLineFields AguaCheckerFrontWholeSource AguaCheckerByteFrame.
Import AguaLFrontInductiveValidationValue AguaLFrontSourceLineFields AguaLFrontInductiveLiveRow AguaLFrontInductiveUtf8Block AguaLFrontDeclUtf8Append AguaLFrontDeclAppendState.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_line_rec_inductive_tag m index types ctors recs ending:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 ScanFastLineLoop.scanLineLoop(frontInput m)(Z.to_nat(U index))true 0 0 LPAbsent=Success(LRDecl(DRInd types ctors recs))ending->
 nth 1(lineRecValue checkerLineReaders m index)(W 0)=W 0.
Proof. rewrite checker_line_readers_source;apply inductive_validation_value. Qed.
Theorem checker_inductive_whole_line names levels lists graph persistent scratch fuel s cursor types ctors recs ending returned final handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 nameScratchOpen names=false->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->WorkSmall(heap s)70->WorkSmall(heap s)71->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(LRDecl(DRInd types ctors recs))ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)]/\locals final=locals s/\AguaL.bytes(heap final)243=AguaL.bytes(heap s)243/\
 ParamReady(heap final)/\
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
 intros Ready State Closed Utf8 Size Small70 Small71 Enough Parsed Run.
 pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 pose proof(@checker_source_byte_frame _ _ _ _ _ _ Run 243%nat)as Input.
 pose proof(checker_front_line_source_object fuel cursor s _ ending Size Enough Parsed ltac:(discriminate))as Driver.
 destruct(line_forward_source _ _ _ _ Parsed ltac:(discriminate))as[Inside[Brace[inner[Object[Bounds End]]]]].
 set(prefix:=ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U cursor)))in *.
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 cbn zeta in Driver;fold prefix in Driver.
 set(start:=W(Z.of_nat prefix))in *.
 set(values:=lineRecValue checkerLineReaders(heap s)(add start(W 1)))in *.
 assert(Cursor:Z.to_nat(U(add start(W 1)))=(prefix+1)%nat).
 { unfold start;rewrite line_natural_next,word_constant_value by lia;apply Nat2Z.id. }
 assert(Tag:nth 1 values(W 0)=W 0).
 { unfold values;eapply checker_line_rec_inductive_tag;[lia|rewrite Cursor;exact Object]. }
 rewrite Driver in Run;unfold frontLineSelected in Run;fold values in Run;rewrite Tag in Run.
 change(U(W 0))with 0 in Run;cbn[Z.eqb]in Run.
 destruct(front_line_return_success _ _ _ _ Run)as[Returned[applied Applied]].
 unfold start in Applied;rewrite line_natural_next in Applied.
 destruct(checker_inductive_dline_history names levels lists graph persistent scratch fuel s(prefix+1)%nat types ctors recs inner applied final
 handles nameHandles levelHandles raw rich Ready State Closed Utf8 Size Small70 Small71 Object Applied)as[_[_ Result]].
 split;[exact Returned|split;[exact Locals|split;[exact Input|exact Result]]].
Qed.
Print Assumptions checker_inductive_whole_line.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveWholeLine.v').write_text(HEADER+TEXT)
 print('Generated actual inductive source-state append and owned physical declaration row.')
if __name__=='__main__':main()
