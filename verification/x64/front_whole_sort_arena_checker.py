#!/usr/bin/env python3
"""Connect direct source sort scanning and the complete actual driver to applyLine."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaCheckerFrontWholeSource AguaCheckerFrontSortArena
 AguaLFrontSourceExprDispatch AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaColumnWordRelation AguaLArenaExprGraph AguaLArenaExprObservation AguaLFrontMemoryExprTable AguaLFrontLevelTable.
Import AguaLFrontSourceExprDispatch AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaColumnWordRelation AguaLArenaExprGraph AguaLArenaExprObservation AguaLFrontMemoryExprTable AguaLFrontLevelTable.
Theorem checker_front_line_sort_arena names levels lists graph fuel s cursor i uIndex ending returned final handles levelHandles st:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(LRExpr i(ERSort uIndex))ending->
 ExprObserved graph(heap s)->NameLevelState names levels(heap s)->
 WordColumnStore word ExprKind(constructorSchema CSort)59(W 0)(fun x=>x)fnvWord(heap s)(exprScratchOpen graph)
 (sortRows(persistentExprs graph))(sortRows(scratchExprs graph))->
 FrontLevelTable levels(heap s)levelHandles(st_levels st)->FrontMemoryExprTable levels lists graph(heap s)handles(st_exprs st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)] /\ locals final=locals s /\ exists graph' value st',
 applyLine st(LRExprSort i uIndex)=inr st' /\ NameLevelState names levels(heap final) /\ ExprObserved graph'(heap final) /\
 WordColumnStore word ExprKind(constructorSchema CSort)59(W 0)(fun x=>x)fnvWord(heap final)(exprScratchOpen graph')
 (sortRows(persistentExprs graph'))(sortRows(scratchExprs graph')) /\
 FrontMemoryExprTable levels lists graph'(heap final)((i,value)::handles)(st_exprs st') /\
 st_names st'=st_names st /\ st_levels st'=st_levels st /\ st_decls st'=st_decls st.
Proof.
 intros Size Enough Parsed Observed Shared Store Levels Table Run.
 pose proof(checker_front_line_source_payload(heap s)cursor _ ending Size Parsed ltac:(discriminate))as Payload.
 pose proof(checker_front_line_source_object fuel cursor s _ ending Size Enough Parsed ltac:(discriminate))as Driver.
 cbn zeta in Payload,Driver.
 set(start:=W(Z.of_nat(ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U cursor)))))in *.
 set(words:=lineRecValue checkerLineReaders(heap s)(add start(W 1)))in *.
 rewrite Driver in Run;rewrite front_line_selected_expr in Run by
 (exact(source_expr_tag(heap s)i(ERSort uIndex)(nth 1 words(W 0))(nth 2 words(W 0))
 (nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))Payload)).
 destruct(front_line_return_success _ _ _ _ Run)as[Return[applied Applied]].
 split;[exact Return|].
 destruct(checker_apply_source_sort names levels lists graph fuel s i uIndex
 (nth 1 words(W 0))(nth 2 words(W 0))(nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))
 applied final handles levelHandles st Payload Observed Shared Store Levels Table Applied)as[Value Post];exact Post.
Qed.
Print Assumptions checker_front_line_sort_arena.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontWholeSortArena.v').write_text(HEADER+TEXT)
 print('Generated whole direct-scanned sort line to source table and Frontend.applyLine.')
if __name__=='__main__':main()
