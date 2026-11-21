#!/usr/bin/env python3
"""Unify original front_line across names, universes, expressions and headers."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaCheckerFrontWholeMixedName AguaCheckerFrontWholeMixedLevel AguaCheckerFrontWholeTenSource
 AguaCheckerFrontHeaderSource AguaLFrontTenSourceState AguaLFrontMixedRecord.
Import AguaLFrontTenSourceState AguaLFrontMixedRecord.
Theorem checker_front_line_mixed_source names levels lists graph persistent scratch fuel s cursor record ending returned final handles nameHandles levelHandles st:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(mixedScanLine record)ending->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)] /\locals final=locals s /\
 exists names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' st',
 applyLine st(mixedFrontendLine record)=inr st' /\
 TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' st' /\
 st_decls st'=st_decls st /\AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.
Proof.
 intros Size Enough Parsed Initial Run;destruct record as[i record|i record|i record|];cbn[mixedScanLine]in Parsed;cbn[mixedFrontendLine].
 - destruct(checker_front_line_mixed_name names levels lists graph persistent scratch fuel s cursor i record ending returned final handles nameHandles levelHandles st
   Size Enough Parsed Initial Run)as(Returned & Locals & names' & value & st' & Applied & After & Exprs & Decls & Bytes).
   split;[exact Returned|split;[exact Locals|]].
   exists names',levels,lists,graph,persistent,scratch,handles,((i,value)::nameHandles),levelHandles,st';exact(conj Applied(conj After(conj Decls Bytes))).
 - destruct(checker_front_line_mixed_level names levels lists graph persistent scratch fuel s cursor i record ending returned final handles nameHandles levelHandles st
   Size Enough Parsed Initial Run)as(Returned & Locals & levels' & value & st' & Applied & After & Exprs & Decls & Bytes).
   split;[exact Returned|split;[exact Locals|]].
   exists names,levels',lists,graph,persistent,scratch,handles,nameHandles,((i,value)::levelHandles),st';exact(conj Applied(conj After(conj Decls Bytes))).
 - destruct(checker_front_line_ten_source names levels lists graph persistent scratch fuel s cursor i record ending returned final handles nameHandles levelHandles st
   Size Enough Parsed Initial Run)as(Returned & Locals & lists' & graph' & persistent' & scratch' & value & st' & Applied & After & Names & Levels & Decls & Bytes).
   split;[exact Returned|split;[exact Locals|]].
   exists names,levels,lists',graph',persistent',scratch',((i,value)::handles),nameHandles,levelHandles,st';exact(conj Applied(conj After(conj Decls Bytes))).
 - destruct(checker_front_line_header_source fuel s cursor ending returned final Size Enough Parsed Run)as[Returned Same];subst final.
   split;[exact Returned|split;[reflexivity|]].
   exists names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,st.
   split;[reflexivity|split;[exact Initial|split;reflexivity]].
Qed.
Print Assumptions checker_front_line_mixed_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontWholeMixedSource.v').write_text(HEADER+TEXT)
 print('Generated unified full mixed source front_line semantics.')
if __name__=='__main__':main()
