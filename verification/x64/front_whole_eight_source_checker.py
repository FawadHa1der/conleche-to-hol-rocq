#!/usr/bin/env python3
"""Connect original direct scanning and front_line to all eight concrete expression cases."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaCheckerFrontWholeSource AguaCheckerFrontEightSourceState AguaCheckerByteFrame
 AguaLFrontSourceExprDispatch AguaLFrontEightSourceState.
Import AguaLFrontSourceExprDispatch AguaLFrontEightSourceState.
Theorem checker_front_line_eight_source names levels lists graph fuel s cursor i record ending returned final handles nameHandles levelHandles st:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(LRExpr i(eightScanRecord record))ending->
 EightSourceState names levels lists graph(heap s)handles nameHandles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)] /\locals final=locals s /\exists lists' graph' value st',
 applyLine st(eightFrontendLine i record)=inr st' /\
 EightSourceState names levels lists' graph'(heap final)((i,value)::handles)nameHandles levelHandles st' /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st /\
 AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.
Proof.
 intros Size Enough Parsed Initial Run.
 pose proof(@checker_source_byte_frame _ _ _ _ _ _ Run 243%nat)as Input.
 pose proof(checker_front_line_source_payload(heap s)cursor _ ending Size Parsed ltac:(discriminate))as Payload.
 pose proof(checker_front_line_source_object fuel cursor s _ ending Size Enough Parsed ltac:(discriminate))as Driver.
 cbn zeta in Payload,Driver.
 set(start:=W(Z.of_nat(ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U cursor)))))in *.
 set(words:=lineRecValue checkerLineReaders(heap s)(add start(W 1)))in *.
 rewrite Driver in Run;rewrite front_line_selected_expr in Run by
 (exact(source_expr_tag(heap s)i(eightScanRecord record)(nth 1 words(W 0))(nth 2 words(W 0))
 (nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))Payload)).
 destruct(front_line_return_success _ _ _ _ Run)as[Return[applied Applied]].
 destruct(checker_apply_eight_source names levels lists graph fuel s i record
 (nth 1 words(W 0))(nth 2 words(W 0))(nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))
 applied final handles nameHandles levelHandles st Payload Initial ltac:(lia)Applied)
 as(_ & Locals & lists' & graph' & value & st' & Source & After & Names & Levels & Decls).
 split;[exact Return|split;[exact Locals|]].
 exists lists',graph',value,st';exact(conj Source(conj After(conj Names(conj Levels(conj Decls Input))))).
Qed.
Print Assumptions checker_front_line_eight_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontWholeEightSource.v').write_text(HEADER+TEXT)
 print('Generated whole original front_line to mixed-eight concrete source semantics.')
if __name__=='__main__':main()
