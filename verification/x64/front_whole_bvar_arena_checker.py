#!/usr/bin/env python3
"""Compose the real line scanner, bvar constructor and expression-ID write."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaCheckerFrontWholeSource AguaCheckerFrontBvarArena AguaLFrontNatIds
 AguaLFrontSourceExprDispatch AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordInternCode AguaLArenaReadFrameStores AguaLArenaExprGraph
 AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLArenaProtectedObservations AguaLArenaExprDenotation AguaLArenaExprMemoryReadback.
Import AguaLFrontNatIds AguaLFrontSourceExprDispatch AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordInternCode AguaLArenaReadFrameStores AguaLArenaExprGraph
 AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLArenaProtectedObservations AguaLArenaExprDenotation AguaLArenaExprMemoryReadback.
Theorem checker_front_line_bvar_arena graph fuel s cursor i n ending returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(LRExpr i(ERBvar n))ending->
 ExprObserved graph(heap s)->
 WordStore word ExprKind(constructorSchema CBVar)fnvWord(heap s)(exprScratchOpen graph)
 (bvarRows(persistentExprs graph))(bvarRows(scratchExprs graph))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)] /\ locals final=locals s /\ exists graph' value,
 ExprObserved graph'(heap final) /\
 WordStore word ExprKind(constructorSchema CBVar)fnvWord(heap final)(exprScratchOpen graph')
 (bvarRows(persistentExprs graph'))(bvarRows(scratchExprs graph')) /\ ExprViewsExtend graph graph' /\
 (forall N L names levels lists rest,denoteMemoryExpr N L names levels lists(heap final)(Datatypes.S rest)value=Some(TreeBvar n)) /\
 exists putFuel built writeValues index,wordId index=i /\
 ConstructorFrame CBVar(heap s)(heap built) /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram putFuel)"expr_put"[index;value]built=Ok(writeValues,final).
Proof.
 intros Size Enough Parsed Observed Store Run.
 pose proof(checker_front_line_source_payload(heap s)cursor _ ending Size Parsed ltac:(discriminate))as Payload.
 pose proof(checker_front_line_source_object fuel cursor s _ ending Size Enough Parsed ltac:(discriminate))as Driver.
 cbn zeta in Payload,Driver.
 set(start:=W(Z.of_nat(ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U cursor)))))in *.
 set(words:=lineRecValue checkerLineReaders(heap s)(add start(W 1)))in *.
 rewrite Driver in Run;rewrite front_line_selected_expr in Run by
 (exact(source_expr_tag(heap s)i(ERBvar n)(nth 1 words(W 0))(nth 2 words(W 0))
 (nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))Payload)).
 destruct(front_line_return_success _ _ _ _ Run)as[Return[applied Applied]].
 destruct(checker_apply_source_bvar graph(Datatypes.S fuel)s i n
 (nth 1 words(W 0))(nth 2 words(W 0))(nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))
 applied final Payload Observed Store Applied)
 as[Values[Locals[Index[graph'[value[AfterObserved[AfterStore[Ext[Meaning[putFuel[built[writeValues[Frame Written]]]]]]]]]]]]].
 split;[exact Return|];split;[exact Locals|];exists graph',value.
 split;[exact AfterObserved|];split;[exact AfterStore|];split;[exact Ext|];split;[exact Meaning|].
 exists putFuel,built,writeValues,(nth 2 words(W 0));split;[exact Index|];split;[exact Frame|exact Written].
Qed.
Print Assumptions checker_front_line_bvar_arena.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 (a.output/'AguaCheckerFrontWholeBvarArena.v').write_text(HEADER+TEXT)
 print('Generated direct source line to physical bvar and actual expression-ID write.')
if __name__=='__main__':main()
