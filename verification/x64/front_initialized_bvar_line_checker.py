#!/usr/bin/env python3
"""Compose actual initialization and directly scanned bvar line acceptance."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaWordAppend
 AguaLArenaExprGraph AguaLArenaExprObservation AguaLFrontExprTable AguaLFrontExprReady AguaLFrontDecodedIds
 AguaCheckerTable AguaCheckerCapacityStage AguaCheckerFrontInitializedPool AguaCheckerFrontInitializedExpr
 AguaCheckerFrontWholeBvarTable.
Import AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaWordAppend
 AguaLArenaExprGraph AguaLArenaExprObservation AguaLFrontExprTable AguaLFrontExprReady AguaLFrontDecodedIds.
Local Opaque checkerTable checkerCapacitySlots.
Theorem checker_initialized_bvar_line names levels lists input pins mode modeValue saved initFuel initReturned ready fuel cursor i n ending returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode modeValue)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram initFuel)"front_init"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode modeValue)243 5 28 30)saved)=Ok(initReturned,ready)->
 Z.of_nat(List.length input)+4<wordModulus->(checkerLineRecBudget(heap ready)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(map(fun b=>Z.to_nat(UB b))input)(Z.to_nat(U cursor))=Success(LRExpr i(ERBvar n))ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]ready=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)] /\ locals final=saved /\ exists graph value st',
 applyLine StateD_init(LRExprBVar i n)=inr st' /\ ExprObserved graph(heap final) /\
 WordStore word ExprKind(constructorSchema CBVar)fnvWord(heap final)(exprScratchOpen graph)
 (bvarRows(persistentExprs graph))(bvarRows(scratchExprs graph)) /\
 FrontExprTable names levels lists graph(heap final)[(i,value)](st_exprs st') /\
 st_names st'=st_names StateD_init /\ st_levels st'=st_levels StateD_init /\ st_decls st'=st_decls StateD_init.
Proof.
 intros Caps Init Size Enough Parsed Run.
 destruct(checker_front_initialized_expr input pins mode modeValue saved initFuel initReturned ready Caps Init)
 as[_[InitialLocals[Observed[Store Table]]]].
 destruct(checker_front_initialized input pins mode modeValue saved initFuel initReturned ready Caps Init)as[_[_[Input Rest]]].
 assert(SizeReady:Z.of_nat(List.length(AguaL.bytes(heap ready)243))+4<wordModulus)by(rewrite Input;exact Size).
 assert(ParsedReady:ScanFastLineNatural.scanLineFwd(frontInput(heap ready))(Z.to_nat(U cursor))=Success(LRExpr i(ERBvar n))ending).
 { unfold frontInput;rewrite Input;exact Parsed. }
 assert(SourceTable:FrontExprTable names levels lists emptyExprGraph(heap ready)[](st_exprs StateD_init)).
 { split;[exact Table|constructor]. }
 destruct(checker_front_line_bvar_table names levels lists emptyExprGraph fuel ready cursor i n ending returned final
 []StateD_init SizeReady Enough ParsedReady Observed Store SourceTable Run)as[Return[Locals Post]].
 split;[exact Return|];split;[rewrite Locals;exact InitialLocals|exact Post].
Qed.
Print Assumptions checker_initialized_bvar_line.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInitializedBvarLine.v').write_text(HEADER+TEXT)
 print('Generated initialized direct-source bvar line acceptance without initial arena premises.')
if __name__=='__main__':main()
