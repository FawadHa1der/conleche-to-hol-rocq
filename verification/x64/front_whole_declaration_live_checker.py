#!/usr/bin/env python3
"""Connect complete ordinary source lines through actual front_line declaration dispatch and hydration."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import ExportC AguaLArenaMemory AguaLStage AguaLFrontSourceLineFields AguaLFrontDeclValidationValue
 AguaLFrontSourceDeclLineReader AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom
 AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontDeclUtf8Append AguaCheckerFrontWholeSource AguaCheckerFrontApplyDLineLive AguaCheckerByteFrame.
Import AguaLArenaMemory AguaLStage AguaLFrontSourceLineFields AguaLFrontDeclValidationValue
 AguaLFrontSourceDeclLineReader AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom
 AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontDeclUtf8Append.
Theorem checker_line_rec_declaration_tag_live m index record ending:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->OrdinaryDeclaration record->
 ScanFastLineLoop.scanLineLoop(frontInput m)(Z.to_nat(U index))true 0 0 LPAbsent=Success(LRDecl record)ending->
 nth 1(lineRecValue checkerLineReaders m index)(W 0)=W 0.
Proof. rewrite checker_line_readers_source;apply ordinary_validation_value. Qed.
Theorem checker_front_line_declaration_live names levels lists graph persistent scratch fuel s cursor record ending returned final
 handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Utf8State raw rich->Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->OrdinaryDeclaration record->
 (checkerLineRecBudget(heap s)<=Datatypes.S(Datatypes.S(Datatypes.S fuel)))%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(LRDecl record)ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel)))))
 "front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)]/\locals final=locals s/\AguaL.bytes(heap final)243=AguaL.bytes(heap s)243/\
 ParamReady(heap final)/\exists declaration decoded index,
 ExportC.applyLine rich(LRDecl record)=inr(appendDeclaration rich decoded)/\
 Utf8State(appendDeclaration raw declaration)(appendDeclaration rich decoded)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles(appendDeclaration raw declaration)/\
 U index<1152921504606846976/\readWord(heap final)(tier0 67)(W 0)=add index(W 1)/\
 LiveDeclarationRow levels(heap final)index declaration.
Proof.
 intros Ready State Utf8 Size Ordinary Enough Parsed Run.
 pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 pose proof(@checker_source_byte_frame _ _ _ _ _ _ Run 243%nat)as Input.
 pose proof(checker_front_line_source_object(Datatypes.S(Datatypes.S fuel))cursor s _ ending Size Enough Parsed ltac:(discriminate))as Driver.
 destruct(line_forward_source _ _ _ _ Parsed ltac:(discriminate))as[Inside[Brace[inner[Object[Bounds End]]]]].
 set(prefix:=ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U cursor)))in *.
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 cbn zeta in Driver;fold prefix in Driver.
 set(start:=W(Z.of_nat prefix))in *.
 set(values:=lineRecValue checkerLineReaders(heap s)(add start(W 1)))in *.
 assert(Cursor:Z.to_nat(U(add start(W 1)))=(prefix+1)%nat).
 { unfold start;rewrite line_natural_next,word_constant_value by lia;apply Nat2Z.id. }
 assert(Tag:nth 1 values(W 0)=W 0).
 { unfold values;eapply checker_line_rec_declaration_tag_live;[lia|exact Ordinary|rewrite Cursor;exact Object]. }
 rewrite Driver in Run;unfold frontLineSelected in Run;fold values in Run;rewrite Tag in Run.
 change(U(W 0))with 0 in Run;cbn[Z.eqb]in Run.
 destruct(front_line_return_success _ _ _ _ Run)as[Returned[applied Applied]].
 unfold start in Applied;rewrite line_natural_next in Applied.
 destruct(checker_apply_dline_live names levels lists graph persistent scratch fuel s(prefix+1)%nat record inner applied final
 handles nameHandles levelHandles raw rich Ready State Utf8 Size Ordinary Object Applied)as[_ Result].
 split;[exact Returned|split;[exact Locals|split;[exact Input|exact Result]]].
Qed.
Print Assumptions checker_line_rec_declaration_tag_live.
Print Assumptions checker_front_line_declaration_live.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontWholeDeclarationLive.v').write_text(HEADER+TEXT)
 print('Generated full source ordinary declaration through actual front_line to rich physical final state.')
if __name__=='__main__':main()
