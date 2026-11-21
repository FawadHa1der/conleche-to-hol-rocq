#!/usr/bin/env python3
"""Complete actual apply_expr literal semantics, deriving its handle bound from source control."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaHandle AguaLArenaSchemas AguaLArenaProtectedObservations
 AguaLArenaLiteralGraphStore AguaLArenaLiteralPoolBounded AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLFrontStringWriteFrame AguaLFrontLiteralSource AguaLFrontExprLiteralAccepted AguaLFrontExprIdFrame AguaLFrontExprIdObserved AguaLFrontExprIdLiteralFrame
 AguaCheckerSourceProgram AguaCheckerFrontExpression AguaCheckerFrontExprIdEffects AguaCheckerFrontNodeLiteral AguaCheckerFrontNodeStringLiteral.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaHandle AguaLArenaSchemas AguaLArenaProtectedObservations
 AguaLArenaLiteralGraphStore AguaLArenaLiteralPoolBounded AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaLFrontStringWriteFrame AguaLFrontLiteralSource AguaLFrontExprLiteralAccepted AguaLFrontExprIdFrame AguaLFrontExprIdObserved AguaLFrontExprIdLiteralFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_node_source_literal_arena literal graph persistent scratch fuel s b c values final:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->PoolOK(heap s)->LiteralPoolBounded(heap s)->
 ExprObserved graph(heap s)->LiteralGraphStore graph(heap s)persistent scratch->SourceLiteralSpan(heap s)b c literal->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(if sourceLiteralIsString literal then "node_lit_str" else "node_lit")[b;c]s=Ok(values,final)->
 U(hd(W 0)values)<hmodulus->
 locals final=locals s /\exists graph' persistent' scratch' value,
 values=[value] /\ExprObserved graph'(heap final) /\LiteralGraphStore graph'(heap final)persistent' scratch' /\
 ExprViewsExtend graph graph' /\physicalExprView(heap final)value=Some(NodeLit literal) /\
 exists written,StringWriteFrame(heap s)written /\PoolPrefixAgree(heap s)written(poolTop(heap s)) /\ConstructorFrame CLit written(heap final).
Proof.
 intros Size Pool Bounds Observed Store Span Run Fit;destruct fuel as[|fuel].
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - destruct literal as[natural|text].
   + apply(checker_node_lit_arena graph persistent scratch fuel s b c natural values final);try assumption;lia.
   + destruct(checker_node_lit_str_arena graph persistent scratch fuel s b c text values final Size Pool Bounds Observed Store Span Run Fit)
     as[Locals[Valid Result]];exact(conj Locals Result).
Qed.
Theorem checker_apply_literal_arena literal graph persistent scratch fuel s index a b c returned final:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->PoolOK(heap s)->LiteralPoolBounded(heap s)->
 ExprObserved graph(heap s)->LiteralGraphStore graph(heap s)persistent scratch->SourceLiteralSpan(heap s)b c literal->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_expr"[sourceLiteralTag literal;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\index<>W 18446744073709551615 /\
 exists graph' persistent' scratch' value,
 ExprObserved graph'(heap final) /\LiteralGraphStore graph'(heap final)persistent' scratch' /\
 ExprViewsExtend graph graph' /\physicalExprView(heap final)value=Some(NodeLit literal) /\
 exists putFuel built writeValues,
 (exists written,StringWriteFrame(heap s)written /\PoolPrefixAgree(heap s)written(poolTop(heap s)) /\ConstructorFrame CLit written(heap built)) /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram putFuel)"expr_put"[index;value]built=Ok(writeValues,final).
Proof.
 intros Size Pool Bounds Observed Store Span Run.
 pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 destruct(checker_apply_expr_accepted fuel s(sourceLiteralTag literal)index a b c returned final Run)
 as(Returned & Index & Fresh & nodeValues & afterNode & putValues & NodeRun & Fit & PutRun).
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ NodeRun)|].
 destruct(expr_node_literal_accepted(sourceLiteralIsString literal)AguaCheckerSourceProgram fuel "expr_node" "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let" "node_proj" "node_const" "node_lit" "node_lit_str"s a b c nodeValues afterNode checker_expr_node_lookup NodeRun)
 as[child[Child Projection]].
 rewrite Projection in Fit;cbn[hd]in Fit.
 destruct(checker_node_source_literal_arena literal graph persistent scratch fuel s b c child afterNode Size Pool Bounds Observed Store Span Child Fit)
 as(ChildLocals & graph' & persistent' & scratch' & value & Values & AfterObserved & AfterStore & Extend & View & Built).
 destruct(checker_front_expr_id_frame "expr_put"(Datatypes.S fuel)[index;hd(W 0)nodeValues]afterNode putValues final ltac:(vm_compute;auto)PutRun)as[PutLocals Frame].
 split;[exact Returned|split;[exact Locals|split;[exact Index|exists graph',persistent',scratch',value]]].
 split;[exact(expr_id_observed graph' _ _ Frame AfterObserved)|split].
 - exact(expr_id_literal_graph graph' _ _ persistent' scratch' Frame AfterStore).
 - split;[exact Extend|split].
   + rewrite(expr_id_view graph' _ _ Frame AfterObserved value);exact View.
   + exists(Datatypes.S fuel),afterNode,putValues;split;[exact Built|rewrite Projection,Values in PutRun;exact PutRun].
Qed.
Print Assumptions checker_node_source_literal_arena.
Print Assumptions checker_apply_literal_arena.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLiteralApplication.v').write_text(TEXT)
 print('Generated complete actual literal apply_expr through physical publication, deriving the result-width guard.')
if __name__=='__main__':main()
