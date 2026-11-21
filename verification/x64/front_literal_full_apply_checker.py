#!/usr/bin/env python3
"""Connect actual literal apply_expr to the full source-state update and exact Syntax literal."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Original freshness, literal dispatch, bounded result and actual dense/
    sparse insertion give the exact frontend state update for both literals. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameLevelState AguaLArenaExprGraph AguaLArenaExprSyntax
 AguaLFrontSourcePayloadNatural AguaLFrontNatIds AguaLFrontExprTable AguaLFrontFullMemoryExprTable AguaLFrontFullMemoryExprPut
 AguaLFrontLiteralSource AguaLFrontTenSourceRecord AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontExprLiteralAccepted
 AguaLFrontExprIdFrame AguaLFrontExprIdListFrame AguaLFrontExprIdLiteralFrame AguaLFrontExprIdResources AguaLFrontExprIdObserved AguaLFrontSevenStoreUpdates
 AguaCheckerSourceProgram AguaCheckerFrontExpression AguaCheckerFrontExprPut AguaCheckerFrontExprIdEffects AguaCheckerFrontLiteralSourceState AguaCheckerFrontLiteralResources.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameLevelState AguaLArenaExprGraph AguaLArenaExprSyntax
 AguaLFrontSourcePayloadNatural AguaLFrontNatIds AguaLFrontExprTable AguaLFrontFullMemoryExprTable AguaLFrontFullMemoryExprPut
 AguaLFrontLiteralSource AguaLFrontTenSourceRecord AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontExprLiteralAccepted
 AguaLFrontExprIdFrame AguaLFrontExprIdListFrame AguaLFrontExprIdLiteralFrame AguaLFrontExprIdResources AguaLFrontExprIdObserved AguaLFrontSevenStoreUpdates.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_literal_full_source literal names levels lists graph persistent scratch fuel s i index a b c returned final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->NaturalValue index i->SourceLiteralSpan(heap s)b c literal->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_expr"[sourceLiteralTag literal;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\exists graph' persistent' scratch' value st',
 applyLine st(literalFrontendLine i literal)=inr st' /\
 TenSourceState names levels lists graph' persistent' scratch'(heap final)((i,value)::handles)nameHandles levelHandles st' /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st.
Proof.
 intros Initial Size IndexNatural Span Run.
 pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 destruct(checker_apply_expr_accepted fuel s(sourceLiteralTag literal)index a b c returned final Run)
 as(Returned & IndexAllowed & FreshRun & nodeValues & built & putValues & NodeRun & Fit & PutRun).
 assert(Index:wordId index=i)by(exact(IndexNatural IndexAllowed)).
 pose proof Initial as[[_ _ _ _ _ _ _ _ _ [oldNF[oldLF Old]] _ _] _].
 destruct(front_expr_table_fresh _ _ _ graph AguaCheckerSourceProgram fuel "expr_fresh" "esp_find"s index[W 0]s handles(st_exprs st)
 checker_expr_fresh_lookup checker_esp_find_lookup Old FreshRun)as(_ & _ & Fresh);rewrite Index in Fresh.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ NodeRun)|].
 destruct(expr_node_literal_accepted(sourceLiteralIsString literal)AguaCheckerSourceProgram fuel "expr_node" "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let" "node_proj" "node_const" "node_lit" "node_lit_str"s a b c nodeValues built checker_expr_node_lookup NodeRun)
 as[child[Child Projection]].
 rewrite Projection in Fit;cbn[hd]in Fit.
 destruct(checker_node_literal_source_state literal names levels lists graph persistent scratch fuel s b c child built handles nameHandles levelHandles st Initial Size Span Child Fit)
 as(ChildLocals & graph' & persistent' & scratch' & value & Values & After & Extend & Meaning).
 destruct After as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 rewrite Projection,Values in PutRun;cbn[hd]in PutRun;rewrite Values in Fit;cbn[hd]in Fit.
 destruct(checker_front_expr_id_frame "expr_put"(Datatypes.S fuel)[index;value]built putValues final ltac:(vm_compute;tauto)PutRun)as[PutLocals Frame].
 destruct(front_full_memory_expr_put names levels lists graph' AguaCheckerSourceProgram(Datatypes.S fuel)"expr_put" "esp_find" "esp_put"
 built index value(Syntax.ELit(literalToSyntax literal))0 0 putValues final handles(st_exprs st)
 checker_expr_put_lookup checker_esp_find_lookup checker_esp_put_complete_lookup Frame Shared Lists Exprs Meaning Fit PutRun)
 as(_ & _ & ExprsFinal);rewrite Index in ExprsFinal.
 split;[exact Returned|split;[exact Locals|]].
 exists graph',persistent',scratch',value,(mkStateD(st_names st)(st_levels st)((i,Syntax.ELit(literalToSyntax literal))::st_exprs st)(st_decls st)).
 split;[exact(literal_frontend_apply st i literal Fresh)|split].
 - constructor;[constructor|exact(expr_id_literal_graph graph' _ _ persistent' scratch' Frame Literals)].
   + exact(front_expr_id_shared_state names levels _ _ Frame Shared).
   + exact(expr_id_pool_ok _ _ Frame Pool).
   + exact(expr_id_name_bounded _ _ Frame NameBounds).
   + exact(expr_id_literal_bounded _ _ Frame LitBounds).
   + exact(expr_id_list_bounded _ _ Frame ListBounds).
   + exact(expr_id_list_columns _ _ _ _ _ Frame Lists).
   + exact(expr_id_observed graph' _ _ Frame Observed).
   + exact(seven_stores_expr_id graph' _ _ Frame Stores).
   + exact(expr_id_const_store graph' _ _ Frame Consts).
   + exact ExprsFinal.
   + exact(expr_id_level_table names levels _ _ levelHandles(st_levels st)Frame Shared Levels).
   + exact(expr_id_name_table names levels _ _ nameHandles(st_names st)Frame Shared Names).
 - repeat split;reflexivity.
Qed.
Print Assumptions checker_apply_literal_full_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLiteralFullApply.v').write_text(TEXT)
 print('Generated actual literal apply_expr exact frontend state update.')
if __name__=='__main__':main()
