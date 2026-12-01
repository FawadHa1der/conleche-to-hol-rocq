#!/usr/bin/env python3
"""Unify every non-declaration source front_line step while retaining the entire declaration arena."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaCheckerFrontWholeMixedNameFullHistory AguaCheckerFrontWholeMixedLevelFullHistory AguaCheckerFrontWholeTenFullHistory
 AguaCheckerFrontHeaderSource AguaLFrontTenSourceState AguaLFrontMixedRecord AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena.
Import AguaLFrontTenSourceState AguaLFrontMixedRecord AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena.
Theorem checker_front_line_mixed_full_arena names levels lists graph persistent scratch fuel s cursor record ending returned final handles nameHandles levelHandles st:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(mixedScanLine record)ending->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)]/\locals final=locals s/\
 exists names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' st',
 applyLine st(mixedFrontendLine record)=inr st'/\
 TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' st'/\
 st_decls st'=st_decls st/\AguaL.bytes(heap final)243=AguaL.bytes(heap s)243/\
 ParamReady(heap final)/\FullDeclarationArena levels'(heap final)(st_decls st').
Proof.
 intros Size Enough Parsed Initial Ready Arena Run;destruct record as[i record|i record|i record|];cbn[mixedScanLine]in Parsed;cbn[mixedFrontendLine].
 - destruct(checker_front_line_mixed_name_full_history names levels lists graph persistent scratch fuel s cursor i record ending returned final handles nameHandles levelHandles st
   Size Enough Parsed Initial Ready Arena Run)as(Returned & Locals & names' & value & st' & Applied & After & Exprs & Decls & Bytes & ReadyFinal & ArenaFinal).
   split;[exact Returned|split;[exact Locals|]].
   exists names',levels,lists,graph,persistent,scratch,handles,((i,value)::nameHandles),levelHandles,st';exact(conj Applied(conj After(conj Decls(conj Bytes(conj ReadyFinal ArenaFinal))))).
 - destruct(checker_front_line_mixed_level_full_history names levels lists graph persistent scratch fuel s cursor i record ending returned final handles nameHandles levelHandles st
   Size Enough Parsed Initial Ready Arena Run)as(Returned & Locals & levels' & value & st' & Applied & After & Exprs & Decls & Bytes & ReadyFinal & ArenaFinal).
   split;[exact Returned|split;[exact Locals|]].
   exists names,levels',lists,graph,persistent,scratch,handles,nameHandles,((i,value)::levelHandles),st';exact(conj Applied(conj After(conj Decls(conj Bytes(conj ReadyFinal ArenaFinal))))).
 - destruct(checker_front_line_ten_full_history names levels lists graph persistent scratch fuel s cursor i record ending returned final handles nameHandles levelHandles st
   Size Enough Parsed Initial Ready Arena Run)as(Returned & Locals & lists' & graph' & persistent' & scratch' & value & st' & Applied & After & Names & Levels & Decls & Bytes & ReadyFinal & ArenaFinal).
   split;[exact Returned|split;[exact Locals|]].
   exists names,levels,lists',graph',persistent',scratch',((i,value)::handles),nameHandles,levelHandles,st';exact(conj Applied(conj After(conj Decls(conj Bytes(conj ReadyFinal ArenaFinal))))).
 - destruct(checker_front_line_header_source fuel s cursor ending returned final Size Enough Parsed Run)as[Returned Same];subst final.
   split;[exact Returned|split;[reflexivity|]].
   exists names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,st.
   split;[reflexivity|split;[exact Initial|split;[reflexivity|split;[reflexivity|exact(conj Ready Arena)]]]].
Qed.
Print Assumptions checker_front_line_mixed_full_arena.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontWholeMixedFullArena.v').write_text(HEADER+TEXT)
 print('Generated full mixed actual front_line preserving every earlier declaration.')
if __name__=='__main__':main()
