#!/usr/bin/env python3
"""Compose arbitrary mixed actual front_line histories through the full arena invariant."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaCheckerFrontWholeMixedSource AguaLFrontTenSourceState AguaLFrontMixedRecord.
Import AguaLFrontTenSourceState AguaLFrontMixedRecord.
Inductive ActualMixedHistory:list mixedRecord->word->state->word->state->Prop:=
| MixedHistoryNil cursor s:ActualMixedHistory[]cursor s cursor s
| MixedHistoryCons record rest cursor s ending returned middle finalCursor final fuel:
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(mixedScanLine record)ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,middle)->
 ActualMixedHistory rest(W(Z.of_nat ending))middle finalCursor final->
 ActualMixedHistory(record::rest)cursor s finalCursor final.
Theorem checker_mixed_history_source records cursor s finalCursor final:
 ActualMixedHistory records cursor s finalCursor final->
 forall names levels lists graph persistent scratch handles nameHandles levelHandles st,
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 exists names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' st',applyMixedLines st records=inr st' /\
 TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' st' /\
 AguaL.bytes(heap final)243=AguaL.bytes(heap s)243 /\locals final=locals s.
Proof.
 intro History;induction History as[cursor s|record rest cursor s ending returned middle finalCursor final fuel Enough Parsed Run History IH];
 intros names levels lists graph persistent scratch handles nameHandles levelHandles st Initial Size.
 - exists names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,st;split;[reflexivity|split;[exact Initial|split;reflexivity]].
 - destruct(checker_front_line_mixed_source names levels lists graph persistent scratch fuel s cursor record ending returned middle handles nameHandles levelHandles st
   Size Enough Parsed Initial Run)as(Returned & Locals & names' & levels' & lists' & graph' & persistent' & scratch' & handles' & nameHandles' & levelHandles' & st' & Applied & After & Decls & Input).
   assert(SizeMiddle:Z.of_nat(List.length(AguaL.bytes(heap middle)243))+4<wordModulus)by(rewrite Input;exact Size).
   destruct(IH names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' st' After SizeMiddle)
   as(names'' & levels'' & lists'' & graph'' & persistent'' & scratch'' & handles'' & nameHandles'' & levelHandles'' & st'' & Fold & Last & FinalInput & FinalLocals).
   exists names'',levels'',lists'',graph'',persistent'',scratch'',handles'',nameHandles'',levelHandles'',st'';split;[cbn[applyMixedLines];rewrite Applied;exact Fold|].
   split;[exact Last|split;[rewrite FinalInput;exact Input|rewrite FinalLocals;exact Locals]].
Qed.
Print Assumptions checker_mixed_history_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontMixedHistory.v').write_text(HEADER+TEXT)
 print('Generated arbitrary mixed actual line histories with full source-state composition.')
if __name__=='__main__':main()
