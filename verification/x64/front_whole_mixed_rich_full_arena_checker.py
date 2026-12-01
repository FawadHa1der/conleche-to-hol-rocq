#!/usr/bin/env python3
"""Retain the full declaration history across original mixed front_line and exact rich ExportC updates."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import ExportC ScanStringValidity AguaLFrontTenSourceState AguaLFrontMixedRecord
 AguaLFrontFileRecord AguaLFrontUtf8State AguaLFrontRichFile AguaLFrontSourceUtf8Validity
 AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaCheckerFrontWholeMixedFullArena.
Import AguaLFrontTenSourceState AguaLFrontMixedRecord AguaLFrontFileRecord AguaLFrontUtf8State
 AguaLFrontRichFile AguaLFrontSourceUtf8Validity AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena.
Theorem checker_front_line_mixed_rich_full_arena names levels lists graph persistent scratch fuel s cursor record ending returned final handles nameHandles levelHandles raw rich:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(mixedScanLine record)ending->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Utf8State raw rich->ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls raw)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)]/\locals final=locals s/\
 exists names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' raw' rich',
 ExportC.applyLine rich(mixedScanLine record)=inr rich'/\Utf8State raw' rich'/\
 TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' raw'/\
 AguaL.bytes(heap final)243=AguaL.bytes(heap s)243/\
 ParamReady(heap final)/\FullDeclarationArena levels'(heap final)(st_decls raw').
Proof.
 intros Size Enough Parsed Initial Utf8 Ready Arena Run.
 destruct(checker_front_line_mixed_full_arena names levels lists graph persistent scratch fuel s cursor record ending returned final handles nameHandles levelHandles raw
 Size Enough Parsed Initial Ready Arena Run)
 as(Returned & Locals & names' & levels' & lists' & graph' & persistent' & scratch' & handles' & nameHandles' & levelHandles' & raw' & Applied & After & Decls & Input & ReadyFinal & ArenaFinal).
 destruct(rich_file_apply raw rich(FileMixed record)raw' Utf8
 (source_record_utf8 _ _ _ _ Parsed)Applied)as[rich'[Rich Utf8Final]].
 split;[exact Returned|split;[exact Locals|]].
 exists names',levels',lists',graph',persistent',scratch',handles',nameHandles',levelHandles',raw',rich'.
 exact(conj Rich(conj Utf8Final(conj After(conj Input(conj ReadyFinal ArenaFinal))))).
Qed.
Print Assumptions checker_front_line_mixed_rich_full_arena.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontWholeMixedRichFullArena.v').write_text(HEADER+TEXT)
 print('Generated exact rich mixed source updates with full prior physical declaration retention.')
if __name__=='__main__':main()
