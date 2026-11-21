#!/usr/bin/env python3
"""Connect actual mixed name and universe front_line calls to the full arena invariant."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
EXTRA=r'''
From ConLeche Require Import AguaCheckerFrontWholeSource AguaCheckerFrontMixedNameSource AguaCheckerFrontMixedLevelSource
 AguaCheckerByteFrame AguaLFrontTenSourceState.
Import AguaLFrontTenSourceState.
'''
def theorem(which):
 cap=which.capitalize();graph='names'if which=='name'else'levels'
 state="names' levels"if which=='name'else"names levels'"
 handles="handles((i,value)::nameHandles)levelHandles"if which=='name'else"handles nameHandles((i,value)::levelHandles)"
 return rf'''Theorem checker_front_line_mixed_{which} names levels lists graph persistent scratch fuel s cursor i record ending returned final handles nameHandles levelHandles st:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(ScanTypes.LR{cap} i record)ending->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)] /\locals final=locals s /\exists {graph}' value st',
 applyLine st(source{cap}Line i record)=inr st' /\
 TenSourceState {state} lists graph persistent scratch(heap final){handles} st' /\
 st_exprs st'=st_exprs st /\st_decls st'=st_decls st /\AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.
Proof.
 intros Size Enough Parsed Initial Run.
 pose proof(@checker_source_byte_frame _ _ _ _ _ _ Run 243%nat)as Input.
 pose proof(checker_front_line_source_payload(heap s)cursor _ ending Size Parsed ltac:(discriminate))as Payload.
 pose proof(checker_front_line_source_object fuel cursor s _ ending Size Enough Parsed ltac:(discriminate))as Driver.
 cbn zeta in Payload,Driver.
 set(start:=W(Z.of_nat(ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U cursor)))))in *.
 set(words:=lineRecValue checkerLineReaders(heap s)(add start(W 1)))in *.
 rewrite Driver in Run;rewrite front_line_selected_record in Run by
 (exact(source_{which}_tag(heap s)i record(nth 1 words(W 0))(nth 2 words(W 0))(nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))Payload)).
 destruct(front_line_return_success _ _ _ _ Run)as[Return[applied Applied]].
 destruct(checker_apply_mixed_source_{which} names levels lists graph persistent scratch fuel s i record
 (nth 1 words(W 0))(nth 2 words(W 0))(nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))
 applied final handles nameHandles levelHandles st Payload {'Size 'if which=='name'else''}Initial Applied)
 as(_ & Locals & {graph}' & value & st' & Source & After & Exprs & Decls).
 split;[exact Return|split;[exact Locals|]].
 exists {graph}',value,st';exact(conj Source(conj After(conj Exprs(conj Decls Input)))).
Qed.
Print Assumptions checker_front_line_mixed_{which}.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 for which in ['name','level']:(a.output/('AguaCheckerFrontWholeMixed'+which.capitalize()+'.v')).write_text(HEADER+EXTRA+theorem(which))
 print('Generated actual mixed name/universe whole-line source refinements.')
if __name__=='__main__':main()
