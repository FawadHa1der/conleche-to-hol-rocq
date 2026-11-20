#!/usr/bin/env python3
"""Compose any finite mixed-eight history of actual directly scanned front_line calls."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaCheckerFrontWholeEightSource AguaLFrontEightSourceState.
Import AguaLFrontEightSourceState.
Inductive ActualEightHistory:list(nat*eightExprRecord)->word->state->word->state->Prop:=
| EightHistoryNil cursor s:ActualEightHistory[]cursor s cursor s
| EightHistoryCons i record rest cursor s ending returned middle finalCursor final fuel:
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(LRExpr i(eightScanRecord record))ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,middle)->
 ActualEightHistory rest(W(Z.of_nat ending))middle finalCursor final->
 ActualEightHistory((i,record)::rest)cursor s finalCursor final.
Fixpoint applyEightLines st records:=match records with
|[]=>inr st
|(i,record)::rest=>match applyLine st(eightFrontendLine i record)with inl e=>inl e|inr next=>applyEightLines next rest end
end.
Theorem checker_eight_history_source records cursor s finalCursor final:
 ActualEightHistory records cursor s finalCursor final->
 forall names levels lists graph handles nameHandles levelHandles st,
 EightSourceState names levels lists graph(heap s)handles nameHandles levelHandles st->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 exists lists' graph' handles' st',applyEightLines st records=inr st' /\
 EightSourceState names levels lists' graph'(heap final)handles' nameHandles levelHandles st' /\
 AguaL.bytes(heap final)243=AguaL.bytes(heap s)243 /\locals final=locals s.
Proof.
 intro History;induction History as[cursor s|i record rest cursor s ending returned middle finalCursor final fuel Enough Parsed Run History IH];
 intros names levels lists graph handles nameHandles levelHandles st Initial Size.
 - exists lists,graph,handles,st;split;[reflexivity|split;[exact Initial|split;reflexivity]].
 - destruct(checker_front_line_eight_source names levels lists graph fuel s cursor i record ending returned middle handles nameHandles levelHandles st
   Size Enough Parsed Initial Run)as(Returned & Locals & lists' & graph' & value & st' & Applied & After & Names & Levels & Decls & Input).
   assert(SizeMiddle:Z.of_nat(List.length(AguaL.bytes(heap middle)243))+4<wordModulus)by(rewrite Input;exact Size).
   destruct(IH names levels lists' graph'((i,value)::handles)nameHandles levelHandles st' After SizeMiddle)
   as(lists'' & graph'' & handles'' & st'' & Fold & Last & FinalInput & FinalLocals).
   exists lists'',graph'',handles'',st'';split;[cbn[applyEightLines];rewrite Applied;exact Fold|].
   split;[exact Last|split;[rewrite FinalInput;exact Input|rewrite FinalLocals;exact Locals]].
Qed.
Print Assumptions checker_eight_history_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontEightHistory.v').write_text(HEADER+TEXT)
 print('Generated arbitrary finite actual mixed-eight line history composition.')
if __name__=='__main__':main()
