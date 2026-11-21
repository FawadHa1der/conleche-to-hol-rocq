#!/usr/bin/env python3
"""Prove exact original header parsing, application, and state preservation."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaCheckerFrontWholeSource AguaCheckerFrontApplyRec.
Theorem checker_front_line_header_source fuel s cursor ending returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success ScanTypes.LRHeader ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)] /\final=s.
Proof.
 intros Size Enough Parsed Run.
 pose proof(checker_front_line_source_payload(heap s)cursor _ ending Size Parsed ltac:(discriminate))as Payload.
 pose proof(checker_front_line_source_object fuel cursor s _ ending Size Enough Parsed ltac:(discriminate))as Driver.
 cbn zeta in Payload,Driver.
 set(start:=W(Z.of_nat(ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U cursor)))))in *.
 set(words:=lineRecValue checkerLineReaders(heap s)(add start(W 1)))in *.
 change(nth 1 words(W 0)=W 7)in Payload.
 rewrite Driver in Run;rewrite front_line_selected_record in Run by(rewrite Payload;change(0<7<=7);lia).
 rewrite Payload,checker_apply_rec_meta in Run;cbn[frontLineReturn]in Run.
 injection Run as Return Final;subst;split;reflexivity.
Qed.
Print Assumptions checker_front_line_header_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontHeaderSource.v').write_text(HEADER+TEXT)
 print('Generated exact header source parsing and unchanged actual state.')
if __name__=='__main__':main()
