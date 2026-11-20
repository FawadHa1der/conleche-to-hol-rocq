#!/usr/bin/env python3
"""Connect the real source scanner and front_line driver to physical let/projection semantics."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaLArenaExprGraph AguaLArenaExprObservation AguaLFrontTripleExprStores AguaLFrontMemoryExprTable
 AguaLArenaTripleExprLayout AguaLFrontExprTripleAccepted AguaLFrontTripleSource AguaLFrontTripleLineFrame
 AguaCheckerFrontLetProjSourceActual AguaCheckerFrontWholeSource AguaCheckerByteFrame AguaLFrontSourceExprDispatch.
Import AguaLArenaExprGraph AguaLArenaExprObservation AguaLFrontTripleExprStores AguaLFrontMemoryExprTable
 AguaLArenaTripleExprLayout AguaLFrontExprTripleAccepted AguaLFrontTripleSource AguaLFrontTripleLineFrame AguaLFrontSourceExprDispatch.
Theorem checker_apply_triple_source_actual kind names levels lists graph fuel s i x y z tag index a b c returned final handles nameHandles levelHandles st:
 LineOutputWords(heap s)(LRExpr i(tripleSourceRecord kind x y z))tag index a b c->
 ExprObserved graph(heap s)->NameLevelState names levels(heap s)->TripleExprStores graph(heap s)->
 FrontNameTable(heap s)nameHandles(st_names st)->FrontLevelTable levels(heap s)levelHandles(st_levels st)->
 FrontMemoryExprTable levels lists graph(heap s)handles(st_exprs st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\exists graph' value st',
 applyLine st(tripleFrontendLine kind i x y z)=inr st' /\NameLevelState names levels(heap final) /\ExprObserved graph'(heap final) /\
 TripleExprStores graph'(heap final) /\FrontMemoryExprTable levels lists graph'(heap final)((i,value)::handles)(st_exprs st') /\
 FrontNameTable(heap final)nameHandles(st_names st') /\FrontLevelTable levels(heap final)levelHandles(st_levels st') /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st /\TripleLineFrame kind(heap s)(heap final).
Proof.
 intros Payload Observed Shared Stores Names Levels Table Run.
 assert(Post:returned=[W 0] /\locals final=locals s /\exists graph' value st',
 applyLine st(tripleFrontendLine kind i x y z)=inr st' /\NameLevelState names levels(heap final) /\ExprObserved graph'(heap final) /\
 TripleExprStores graph'(heap final) /\FrontMemoryExprTable levels lists graph'(heap final)((i,value)::handles)(st_exprs st') /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st /\TripleLineFrame kind(heap s)(heap final)).
 { destruct kind.
   - exact(checker_apply_source_let_actual names levels lists graph fuel s i x y z tag index a b c returned final handles st Payload Observed Shared Stores Table Run).
   - exact(checker_apply_source_proj_actual names levels lists graph fuel s i x y z tag index a b c returned final nameHandles handles st Payload Observed Shared Stores Names Table Run). }
 destruct Post as[Returned[Locals[graph'[value[st'[Source[Final[Obs[All[Table'[SameNames[SameLevels[SameDecls Frame]]]]]]]]]]]]].
 split;[exact Returned|];split;[exact Locals|];exists graph',value,st';split;[exact Source|];split;[exact Final|];split;[exact Obs|];split;[exact All|];split;[exact Table'|];split.
 - rewrite SameNames;exact(triple_line_name_table kind names levels _ _ nameHandles(st_names st)Frame Shared Names).
 - split;[rewrite SameLevels;exact(triple_line_level_table kind names levels _ _ levelHandles(st_levels st)Frame Shared Levels)|].
   split;[exact SameNames|];split;[exact SameLevels|];split;assumption.
Qed.
Theorem checker_front_line_triple_source_actual kind names levels lists graph fuel s cursor i x y z ending returned final handles nameHandles levelHandles st:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(LRExpr i(tripleSourceRecord kind x y z))ending->
 ExprObserved graph(heap s)->NameLevelState names levels(heap s)->TripleExprStores graph(heap s)->
 FrontNameTable(heap s)nameHandles(st_names st)->FrontLevelTable levels(heap s)levelHandles(st_levels st)->
 FrontMemoryExprTable levels lists graph(heap s)handles(st_exprs st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)] /\locals final=locals s /\exists graph' value st',
 applyLine st(tripleFrontendLine kind i x y z)=inr st' /\NameLevelState names levels(heap final) /\ExprObserved graph'(heap final) /\
 TripleExprStores graph'(heap final) /\FrontMemoryExprTable levels lists graph'(heap final)((i,value)::handles)(st_exprs st') /\
 FrontNameTable(heap final)nameHandles(st_names st') /\FrontLevelTable levels(heap final)levelHandles(st_levels st') /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st /\TripleLineFrame kind(heap s)(heap final) /\
 AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.
Proof.
 intros Size Enough Parsed Observed Shared Stores Names Levels Table Run.
 pose proof(@checker_source_byte_frame _ _ _ _ _ _ Run 243%nat)as Input.
 pose proof(checker_front_line_source_payload(heap s)cursor _ ending Size Parsed ltac:(discriminate))as Payload.
 pose proof(checker_front_line_source_object fuel cursor s _ ending Size Enough Parsed ltac:(discriminate))as Driver.
 cbn zeta in Payload,Driver.
 set(start:=W(Z.of_nat(ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U cursor)))))in *.
 set(words:=lineRecValue checkerLineReaders(heap s)(add start(W 1)))in *.
 rewrite Driver in Run;rewrite front_line_selected_expr in Run by
 (exact(source_expr_tag(heap s)i(tripleSourceRecord kind x y z)(nth 1 words(W 0))(nth 2 words(W 0))
 (nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))Payload)).
 destruct(front_line_return_success _ _ _ _ Run)as[Return[applied Applied]].
 destruct(checker_apply_triple_source_actual kind names levels lists graph fuel s i x y z
 (nth 1 words(W 0))(nth 2 words(W 0))(nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))
 applied final handles nameHandles levelHandles st Payload Observed Shared Stores Names Levels Table Applied)
 as[_ [Locals [graph' [value [st' [Source [Final [Obs [All [Table' [Names' [Levels' [SameNames [SameLevels [SameDecls Frame]]]]]]]]]]]]]]].
 split;[exact Return|];split;[exact Locals|];exists graph',value,st';split;[exact Source|];split;[exact Final|];split;[exact Obs|];split;[exact All|];split;[exact Table'|];split;[exact Names'|];split;[exact Levels'|];split;[exact SameNames|];split;[exact SameLevels|];split;[exact SameDecls|];split;assumption.
Qed.
Print Assumptions checker_apply_triple_source_actual.
Print Assumptions checker_front_line_triple_source_actual.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);target=a.output/'AguaCheckerFrontWholeLetProjActual.v'
 if target.exists():raise ValueError('refusing overwrite '+str(target))
 target.write_text(HEADER+TEXT);print('Generated whole actual scanned let/projection frontend proofs.')
if __name__=='__main__':main()
