#!/usr/bin/env python3
"""Unify real front_line for mixed, blank and ordinary declaration records with rich arena semantics."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import ExportC AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontFileRecord
 AguaLFrontOrdinaryFileRecord AguaLFrontParamPutRoom AguaLFrontDeclArena AguaLFrontDeclUtf8Append
 AguaCheckerFrontWholeMixedRichArena AguaCheckerFrontWholeDeclarationHistory AguaCheckerFrontBlankSource.
Import AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontFileRecord AguaLFrontOrdinaryFileRecord
 AguaLFrontParamPutRoom AguaLFrontDeclArena AguaLFrontDeclUtf8Append.
Theorem checker_front_line_ordinary_file names levels lists graph persistent scratch fuel s cursor record ending returned final handles nameHandles levelHandles raw rich:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S(Datatypes.S(Datatypes.S fuel)))%nat->
 ordinaryFileAllowed record->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(ordinaryFileScanLine record)ending->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Utf8State raw rich->ParamReady(heap s)->DeclarationArena levels(heap s)(st_decls raw)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel)))))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)]/\locals final=locals s/\
 exists names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' raw' rich',
 ExportC.applyLine rich(ordinaryFileScanLine record)=inr rich'/\Utf8State raw' rich'/\
 TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' raw'/\
 AguaL.bytes(heap final)243=AguaL.bytes(heap s)243/\
 ParamReady(heap final)/\DeclarationArena levels'(heap final)(st_decls raw').
Proof.
 intros Size Enough Allowed Parsed Initial Utf8 Ready Arena Run;destruct record as[[record|]|record];cbn[ordinaryFileScanLine fileScanLine]in *.
 - exact(checker_front_line_mixed_rich_arena names levels lists graph persistent scratch(Datatypes.S(Datatypes.S fuel))s cursor record ending returned final
   handles nameHandles levelHandles raw rich Size Enough Parsed Initial Utf8 Ready Arena Run).
 - rewrite(checker_front_line_blank_source(Datatypes.S(Datatypes.S fuel))s cursor ending Size Enough Parsed)in Run.
   injection Run as Returned Same;subst final;split;[symmetry;exact Returned|split;[reflexivity|]].
   exists names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,raw,rich.
   split;[reflexivity|split;[exact Utf8|split;[exact Initial|split;[reflexivity|exact(conj Ready Arena)]]]].
 - destruct(checker_front_line_declaration_history names levels lists graph persistent scratch fuel s cursor record ending returned final
   handles nameHandles levelHandles raw rich Ready Initial Utf8 Arena Size Allowed Enough Parsed Run)
   as(Returned & Locals & Input & ReadyFinal & declaration & decoded & Applied & Utf8Final & After & ArenaFinal).
   split;[exact Returned|split;[exact Locals|]].
   exists names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,(appendDeclaration raw declaration),(appendDeclaration rich decoded).
   exact(conj Applied(conj Utf8Final(conj After(conj Input(conj ReadyFinal ArenaFinal))))).
Qed.
Print Assumptions checker_front_line_ordinary_file.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontWholeOrdinaryFile.v').write_text(HEADER+TEXT)
 print('Generated unified actual mixed/blank/ordinary-declaration source-line hydration.')
if __name__=='__main__':main()
