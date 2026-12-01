#!/usr/bin/env python3
"""Connect complete ordinary source lines to the full ordered rich declaration arena."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import ExportC AguaLArenaMemory AguaLFrontSourceDeclLineReader AguaLFrontTenSourceState
 AguaLFrontUtf8State AguaLFrontParamPutRoom AguaLFrontDeclRowLifetime AguaLFrontDeclUtf8Append
 AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationArenaStep AguaCheckerFrontWholeDeclarationLive AguaCheckerFrontWholeDeclarationFullRows.
Import AguaLArenaMemory AguaLFrontSourceDeclLineReader AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontParamPutRoom AguaLFrontDeclRowLifetime AguaLFrontDeclUtf8Append AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationArenaStep.
Theorem checker_front_line_declaration_full_history names levels lists graph persistent scratch fuel s cursor record ending returned final
 handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Utf8State raw rich->FullDeclarationArena levels(heap s)(st_decls raw)->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->OrdinaryDeclaration record->
 (checkerLineRecBudget(heap s)<=Datatypes.S(Datatypes.S(Datatypes.S fuel)))%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(LRDecl record)ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel)))))
 "front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)]/\locals final=locals s/\AguaL.bytes(heap final)243=AguaL.bytes(heap s)243/\
 ParamReady(heap final)/\exists declaration decoded,
 ExportC.applyLine rich(LRDecl record)=inr(appendDeclaration rich decoded)/\
 Utf8State(appendDeclaration raw declaration)(appendDeclaration rich decoded)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles(appendDeclaration raw declaration)/\
 FullDeclarationArena levels(heap final)(st_decls(appendDeclaration raw declaration)).
Proof.
 intros Ready State Utf8 Arena Size Ordinary Enough Parsed Run.
 destruct(checker_front_line_declaration_full_rows names levels lists graph persistent scratch fuel s cursor record ending returned final
 handles nameHandles levelHandles raw Ready State Size Ordinary Enough Parsed Run)as[Rows Count].
 destruct(checker_front_line_declaration_live names levels lists graph persistent scratch fuel s cursor record ending returned final
 handles nameHandles levelHandles raw rich Ready State Utf8 Size Ordinary Enough Parsed Run)
 as(Returned & Locals & Input & ReadyFinal & declaration & decoded & index & Rich & Utf8Final & StateFinal & Small & Header & New).
 split;[exact Returned|split;[exact Locals|split;[exact Input|split;[exact ReadyFinal|exists declaration,decoded]]]].
 split;[exact Rich|split;[exact Utf8Final|split;[exact StateFinal|]]].
 change(FullDeclarationArena levels(heap final)(st_decls raw++[declaration])).
 exact(full_declaration_arena_step levels(heap s)(heap final)(st_decls raw)declaration index Arena Rows Count Small Header New).
Qed.
Print Assumptions checker_front_line_declaration_full_history.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontWholeDeclarationFullHistory.v').write_text(HEADER+TEXT)
 print('Generated complete ordinary source line to ordered rich declaration arena preservation.')
if __name__=='__main__':main()
