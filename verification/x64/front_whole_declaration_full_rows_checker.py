#!/usr/bin/env python3
"""Derive preservation of every earlier declaration from the full original front_line call."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaLArenaMemory AguaLStage AguaLFrontSourceLineFields
 AguaLFrontSourceDeclLineReader AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena
 AguaCheckerFrontWholeSource AguaCheckerFrontWholeDeclarationLive AguaCheckerFrontApplyDLineFullHistory.
Import AguaLArenaMemory AguaLStage AguaLFrontSourceLineFields
 AguaLFrontSourceDeclLineReader AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena.
Theorem checker_front_line_declaration_full_rows names levels lists graph persistent scratch fuel s cursor record ending returned final
 handles nameHandles levelHandles raw:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->OrdinaryDeclaration record->
 (checkerLineRecBudget(heap s)<=Datatypes.S(Datatypes.S(Datatypes.S fuel)))%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(LRDecl record)ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel)))))
 "front_line"[cursor]s=Ok(returned,final)->
 FullDeclarationRowsPreserved levels(heap s)(heap final)/\U(fullDeclarationCount(heap final))=U(fullDeclarationCount(heap s))+1.
Proof.
 intros Ready State Size Ordinary Enough Parsed Run.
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
 exact(checker_apply_dline_full_history names levels lists graph persistent scratch fuel s(prefix+1)%nat record inner applied final
 handles nameHandles levelHandles raw Ready State Size Ordinary Object Applied).
Qed.
Print Assumptions checker_front_line_declaration_full_rows.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontWholeDeclarationFullRows.v').write_text(HEADER+TEXT)
 print('Generated full original declaration line preservation of all earlier physical rows.')
if __name__=='__main__':main()
