#!/usr/bin/env python3
"""Connect direct source sort scanning and the complete actual driver to applyLine."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaCheckerFrontWholeSource AguaCheckerFrontBasicSourceState AguaCheckerByteFrame
 AguaLFrontSourceExprDispatch AguaLFrontBasicSourceState AguaLFrontBasicLineFrame.
Import AguaLFrontSourceExprDispatch AguaLFrontBasicSourceState AguaLFrontBasicLineFrame.
Theorem checker_front_line_basic_source names levels lists graph fuel s cursor i record ending returned final handles levelHandles st:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(LRExpr i(basicScanRecord record))ending->
 BasicSourceState names levels lists graph(heap s)handles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)] /\locals final=locals s /\exists graph' value st',
 applyLine st(basicFrontendLine i record)=inr st' /\
 BasicSourceState names levels lists graph'(heap final)((i,value)::handles)levelHandles st' /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st /\
 BasicLineFrame(heap s)(heap final) /\AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.
Proof.
 intros Size Enough Parsed Initial Run.
 pose proof(@checker_source_byte_frame _ _ _ _ _ _ Run 243%nat)as Input.
 pose proof(checker_front_line_source_payload(heap s)cursor _ ending Size Parsed ltac:(discriminate))as Payload.
 pose proof(checker_front_line_source_object fuel cursor s _ ending Size Enough Parsed ltac:(discriminate))as Driver.
 cbn zeta in Payload,Driver.
 set(start:=W(Z.of_nat(ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U cursor)))))in *.
 set(words:=lineRecValue checkerLineReaders(heap s)(add start(W 1)))in *.
 rewrite Driver in Run;rewrite front_line_selected_expr in Run by
 (exact(source_expr_tag(heap s)i(basicScanRecord record)(nth 1 words(W 0))(nth 2 words(W 0))
 (nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))Payload)).
 destruct(front_line_return_success _ _ _ _ Run)as[Return[applied Applied]].
 destruct(checker_apply_basic_source names levels lists graph fuel s i record
 (nth 1 words(W 0))(nth 2 words(W 0))(nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))
 applied final handles levelHandles st Payload Initial Applied)
 as[_[Locals[graph'[value[st'[Source[After[Names[Levels[Decls Frame]]]]]]]]]].
 split;[exact Return|];split;[exact Locals|];exists graph',value,st'.
 split;[exact Source|];split;[exact After|];split;[exact Names|];split;[exact Levels|];split;[exact Decls|];split;assumption.
Qed.
Print Assumptions checker_front_line_basic_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontWholeBasicSource.v').write_text(HEADER+TEXT)
 print('Generated whole direct-scanned mixed basic expression line to source table and Frontend.applyLine.')
if __name__=='__main__':main()
