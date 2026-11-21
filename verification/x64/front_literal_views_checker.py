#!/usr/bin/env python3
"""Derive list and expression view retention through actual natural/string application."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaExprObservation
 AguaLArenaExprBvarExtension AguaLArenaExprObservedEquivalent AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListRelation AguaLArenaUniverseListObservedEquivalent AguaLFrontLiteralSource AguaLFrontExprLiteralAccepted
 AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontExprIdListFrame AguaLFrontExprIdObserved
 AguaCheckerSourceProgram AguaCheckerFrontExpression AguaCheckerFrontExprIdEffects AguaCheckerFrontLiteralSourceState.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaExprObservation
 AguaLArenaExprBvarExtension AguaLArenaExprObservedEquivalent AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListRelation AguaLArenaUniverseListObservedEquivalent AguaLFrontLiteralSource AguaLFrontExprLiteralAccepted
 AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontExprIdListFrame AguaLFrontExprIdObserved.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_literal_views literal names levels lists graph persistent scratch fuel s index a b c returned final
 handles nameHandles levelHandles st afterLists afterGraph:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->SourceLiteralSpan(heap s)b c literal->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_expr"[sourceLiteralTag literal;index;a;b;c]s=Ok(returned,final)->
 UniverseListsObserved afterLists(heap final)->ExprObserved afterGraph(heap final)->
 UniverseListViewsExtend lists afterLists/\ExprViewsExtend graph afterGraph.
Proof.
 intros Initial Size Span Run ListsAfter GraphAfter.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 destruct(checker_apply_expr_accepted fuel s(sourceLiteralTag literal)index a b c returned final Run)
 as(Returned & IndexAllowed & FreshRun & nodeValues & built & putValues & NodeRun & Fit & PutRun).
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ NodeRun)|].
 destruct(expr_node_literal_accepted(sourceLiteralIsString literal)AguaCheckerSourceProgram fuel "expr_node" "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let" "node_proj" "node_const" "node_lit" "node_lit_str"s a b c nodeValues built checker_expr_node_lookup NodeRun)
 as[child[Child Projection]].
 rewrite Projection in Fit;cbn[hd]in Fit.
 destruct(checker_node_literal_source_state literal names levels lists graph persistent scratch fuel s b c child built handles nameHandles levelHandles st Initial Size Span Child Fit)
 as(ChildLocals & next & persistent' & scratch' & value & Values & After & Extend & Meaning).
 destruct After as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 destruct(checker_front_expr_id_frame "expr_put"(Datatypes.S fuel)[index;hd(W 0)nodeValues]built putValues final ltac:(vm_compute;tauto)PutRun)as[_ Frame].
 pose proof(expr_id_list_columns _ _ _ _ _ Frame Lists)as ListsFinal.
 pose proof(expr_id_observed next _ _ Frame Observed)as GraphFinal.
 split.
 - exact(observed_universe_list_extend lists afterLists(heap final)(universe_list_store_observed lists _ (proj1 ListsFinal))ListsAfter).
 - intros h node Read;apply(observed_expr_extend next afterGraph(heap final)GraphFinal GraphAfter),Extend;exact Read.
Qed.
Print Assumptions checker_apply_literal_views.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLiteralViews.v').write_text(TEXT)
 print('Generated actual natural/string expression retention of all prior arena views.')
if __name__=='__main__':main()
