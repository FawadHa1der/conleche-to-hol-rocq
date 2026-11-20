#!/usr/bin/env python3
"""Compose any finite mixed seven history of actual directly scanned front_line calls."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaCheckerFrontWholeSevenSource AguaLFrontSevenSourceState
 AguaLArenaExprGraph AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaCheckerTable AguaCheckerCapacityStage AguaCheckerFrontInitializedSevenSource.
Import AguaLFrontSevenSourceState AguaLArenaExprGraph AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables.
Local Opaque checkerTable checkerCapacitySlots.
Inductive ActualSevenHistory:list(nat*sevenExprRecord)->word->state->word->state->Prop:=
| SevenHistoryNil cursor s:ActualSevenHistory[]cursor s cursor s
| SevenHistoryCons i record rest cursor s ending returned middle finalCursor final fuel:
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(LRExpr i(sevenScanRecord record))ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,middle)->
 ActualSevenHistory rest(W(Z.of_nat ending))middle finalCursor final->
 ActualSevenHistory((i,record)::rest)cursor s finalCursor final.
Fixpoint applySevenLines st records:=match records with
|[]=>inr st
|(i,record)::rest=>match applyLine st(sevenFrontendLine i record)with inl e=>inl e|inr next=>applySevenLines next rest end
end.
Theorem checker_seven_history_source records cursor s finalCursor final:
 ActualSevenHistory records cursor s finalCursor final->
 forall names levels lists graph handles levelHandles st,
 SevenSourceState names levels lists graph(heap s)handles levelHandles st->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 exists graph' handles' st',applySevenLines st records=inr st' /\
 SevenSourceState names levels lists graph'(heap final)handles' levelHandles st' /\
 AguaL.bytes(heap final)243=AguaL.bytes(heap s)243 /\locals final=locals s.
Proof.
 intro History;induction History as[cursor s|i record rest cursor s ending returned middle finalCursor final fuel Enough Parsed Run History IH];
 intros names levels lists graph handles levelHandles st Initial Size.
 - exists graph,handles,st;split;[reflexivity|];split;[exact Initial|];split;reflexivity.
 - destruct(checker_front_line_seven_source names levels lists graph fuel s cursor i record ending returned middle handles levelHandles st
   Size Enough Parsed Initial Run)as[Returned[Locals[graph'[value[st'[Applied[After[Names[Levels[Decls[Frame Input]]]]]]]]]]].
   assert(SizeMiddle:Z.of_nat(List.length(AguaL.bytes(heap middle)243))+4<wordModulus)by(rewrite Input;exact Size).
   destruct(IH names levels lists graph'((i,value)::handles)levelHandles st' After SizeMiddle)
   as[graph''[handles''[st''[Fold[Last[FinalInput FinalLocals]]]]]].
   exists graph'',handles'',st'';split;[cbn[applySevenLines];rewrite Applied;exact Fold|].
   split;[exact Last|];split;[rewrite FinalInput;exact Input|rewrite FinalLocals;exact Locals].
Qed.
Theorem checker_initialized_seven_history lists input pins mode modeValue saved initFuel initReturned ready records cursor finalCursor final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode modeValue)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram initFuel)"front_init"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)saved)=Ok(initReturned,ready)->
 Z.of_nat(List.length input)+4<wordModulus->ActualSevenHistory records cursor ready finalCursor final->
 exists names levels levelValue graph handles st,
 applySevenLines StateD_init records=inr st /\SevenSourceState names levels lists graph(heap final)handles[(0%nat,levelValue)]st /\
 AguaL.bytes(heap final)243=input /\locals final=saved.
Proof.
 intros Caps Init Size History.
 destruct(checker_front_initialized_seven_source lists input pins mode modeValue saved initFuel initReturned ready Caps Init)
 as[Return[Locals[Input[names[levels[levelValue Initial]]]]]].
 assert(SizeReady:Z.of_nat(List.length(AguaL.bytes(heap ready)243))+4<wordModulus)by(rewrite Input;exact Size).
 destruct(checker_seven_history_source records cursor ready finalCursor final History names levels lists emptyExprGraph[][(0%nat,levelValue)]StateD_init Initial SizeReady)
 as[graph[handles[st[Fold[Last[FinalInput FinalLocals]]]]]].
 exists names,levels,levelValue,graph,handles,st;split;[exact Fold|];split;[exact Last|];split;
 [rewrite FinalInput;exact Input|rewrite FinalLocals;exact Locals].
Qed.
Print Assumptions checker_seven_history_source.
Print Assumptions checker_initialized_seven_history.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontSevenHistory.v').write_text(HEADER+TEXT)
 print('Generated arbitrary finite actual mixed seven line history composition.')
if __name__=='__main__':main()
