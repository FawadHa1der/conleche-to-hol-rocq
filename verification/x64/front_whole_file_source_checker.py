#!/usr/bin/env python3
"""Compose mixed and blank original front_line semantics with the full arena invariant."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaCheckerFrontWholeMixedSource AguaCheckerFrontBlankSource AguaLFrontTenSourceState AguaLFrontFileRecord.
Import AguaLFrontTenSourceState AguaLFrontFileRecord.
Theorem checker_front_line_file_source names levels lists graph persistent scratch fuel s cursor record ending returned final handles nameHandles levelHandles st:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(fileScanLine record)ending->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)] /\locals final=locals s /\
 exists names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' st',
 applyLine st(fileFrontendLine record)=inr st' /\
 TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' st' /\
 st_decls st'=st_decls st /\AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.
Proof.
 intros Size Enough Parsed Initial Run;destruct record as[record|];cbn[fileScanLine]in Parsed;cbn[fileFrontendLine].
 - exact(checker_front_line_mixed_source names levels lists graph persistent scratch fuel s cursor record ending returned final handles nameHandles levelHandles st
   Size Enough Parsed Initial Run).
 - rewrite(checker_front_line_blank_source fuel s cursor ending Size Enough Parsed)in Run;injection Run as Returned Same;subst final.
   split;[symmetry;exact Returned|split;[reflexivity|]].
   exists names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,st.
   split;[reflexivity|split;[exact Initial|split;reflexivity]].
Qed.
Print Assumptions checker_front_line_file_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontWholeFileSource.v').write_text(HEADER+TEXT)
 print('Generated original mixed and blank whole-line source semantics.')
if __name__=='__main__':main()
