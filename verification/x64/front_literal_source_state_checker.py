#!/usr/bin/env python3
"""Connect actual literal nodes to all concrete source-state and expression meanings."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Both original literal node calls preserve the complete ten-constructor
    state and compute the exact Syntax literal using physical memory readers. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaHandle AguaLArenaNameLevelState AguaLArenaUniverseListGraph AguaLArenaUniverseListRelation
 AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprPhysical AguaLArenaExprBvarExtension AguaLArenaExprLiteralUpdate AguaLArenaExprSyntax AguaLArenaExprMemoryReadback AguaLArenaFullExprMemory
 AguaLArenaLiteralRawProjection AguaLArenaLiteralGraphStore AguaLFrontFullMemoryExprTable AguaLFrontFullMemoryExprFrame AguaLFrontLiteralSource AguaLFrontLiteralCallFrame AguaLFrontLiteralConstructedGraph
 AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontNameTableFrame AguaLFrontLevelTableFrame
 AguaCheckerSourceProgram AguaCheckerFrontLiteralApplication AguaCheckerFrontLiteralResources AguaCheckerFrontLiteralCallFrame.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaNameLevelState AguaLArenaUniverseListGraph AguaLArenaUniverseListRelation
 AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprPhysical AguaLArenaExprBvarExtension AguaLArenaExprLiteralUpdate AguaLArenaExprSyntax AguaLArenaExprMemoryReadback AguaLArenaFullExprMemory
 AguaLArenaLiteralRawProjection AguaLArenaLiteralGraphStore AguaLFrontFullMemoryExprTable AguaLFrontFullMemoryExprFrame AguaLFrontLiteralSource AguaLFrontLiteralCallFrame AguaLFrontLiteralConstructedGraph
 AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontNameTableFrame AguaLFrontLevelTableFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_node_literal_source_state literal names levels lists graph persistent scratch fuel s b c values final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->SourceLiteralSpan(heap s)b c literal->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(literalSourceNode(sourceLiteralIsString literal))[b;c]s=Ok(values,final)->
 U(hd(W 0)values)<hmodulus->
 locals final=locals s /\exists graph' persistent' scratch' value,
 values=[value] /\TenSourceState names levels lists graph' persistent'(scratch')(heap final)handles nameHandles levelHandles st /\
 ExprViewsExtend graph graph' /\FullMemoryExprMeaning levels graph'(heap final)0 0 value(Syntax.ELit(literalToSyntax literal)).
Proof.
 intros[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals]Size Span Run Fit.
 destruct(checker_node_source_literal_arena literal graph persistent scratch fuel s b c values final Size Pool LitBounds Observed Literals Span Run Fit)
 as(Locals & graph' & persistent' & scratch' & value & Values & Observed' & Literals' & Extend & View & Footprint).
 pose proof(checker_node_literal_call_frame(sourceLiteralIsString literal)fuel s b c values final Pool Run)as Call.
 destruct(checker_node_literal_resources(sourceLiteralIsString literal)fuel s b c values final(exprScratchOpen graph)persistent scratch Pool LitBounds(literal_graph_raw _ _ _ _ Literals)Run)as[Pool' LitBounds'].
 pose proof(literal_call_shared names levels _ _ Call NameBounds Shared)as Shared'.
 pose proof(literal_call_list_columns lists _ _ Call ListBounds Lists)as Lists'.
 destruct(literal_constructed_graph graph graph' _ _ persistent' scratch' Call LitBounds Observed Stores Consts Observed' Literals')
 as(ObservedR & StoresR & ConstsR & LiteralsR & ExtendR).
 set(restored:=exprLiteralUpdate graph(literalProjectedRows persistent')(literalProjectedRows scratch')).
 assert(ExtendAll:ExprViewsExtend graph restored).
 { intros h node Read;apply ExtendR,Extend;exact Read. }
 assert(ExprsR:FrontFullMemoryExprTable levels restored(heap final)handles(st_exprs st)).
 { exact(full_memory_expr_table_frame names levels lists lists graph restored _ _ handles(st_exprs st)
 (state_names _ _ _ Shared)(state_names _ _ _ Shared')(universe_list_store_observed lists _ (proj1 Lists))
 (universe_list_store_observed lists _ (proj1 Lists'))(fun _ _ H=>H)ExtendAll(literal_call_expr_table _ _ Call)Exprs). }
 split;[exact Locals|exists restored,persistent',scratch',value;split;[exact Values|split]].
 - constructor;[constructor;try assumption|exact LiteralsR].
   + exact(literal_call_name_bound _ _ Call NameBounds).
   + exact(literal_call_list_bound _ _ Call ListBounds).
   + exact(front_level_table_names_frame names names levels _ _ levelHandles(st_levels st)
     (state_names _ _ _ Shared)(state_names _ _ _ Shared')(fun _ _ H=>H)(state_levels _ _ _ Shared')(literal_call_level_table _ _ Call)Levels).
   + exact(front_name_table_frame names names _ _ nameHandles(st_names st)
     (state_names _ _ _ Shared)(state_names _ _ _ Shared')(fun _ _ H=>H)(literal_call_name_table _ _ Call)Names).
 - split;[exact ExtendAll|].
   apply(full_memory_expr_readback levels restored(heap final)0 0 1 value _ ObservedR).
   unfold denoteFullMemoryExpr;cbn[denoteMemoryExpr];rewrite View;reflexivity.
Qed.
Print Assumptions checker_node_literal_source_state.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLiteralSourceState.v').write_text(TEXT)
 print('Generated exact literal node semantics and full mixed source-state preservation.')
if __name__=='__main__':main()
