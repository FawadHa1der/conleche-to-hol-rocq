#!/usr/bin/env python3
"""Preserve the complete literal raw store through actual earlier expression calls."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Actual earlier expression executions preserve all literal raw keys and
    slots, including the pool-writing prefix of constant construction. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend ScanTypes X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaPool AguaLArenaLiteralPoolBounded AguaLArenaLiteralGraphStore
 AguaLArenaNameLevelState AguaLArenaUniverseListSyntax AguaLFrontExprConstAccepted AguaLFrontExprIdLiteralFrame AguaLFrontLiteralReadFrame
 AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload AguaLFrontSevenSourceState AguaLFrontEightSourceState AguaLFrontSevenAuxiliaryFrame
 AguaCheckerSourceProgram AguaCheckerFrontExpression AguaCheckerFrontExprIdEffects AguaCheckerFrontConstantCallFrame AguaCheckerFrontSevenSourceState.
Import ListNotations ScanTypes X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaPool AguaLArenaLiteralPoolBounded AguaLArenaLiteralGraphStore
 AguaLArenaNameLevelState AguaLArenaUniverseListSyntax AguaLFrontExprConstAccepted AguaLFrontExprIdLiteralFrame AguaLFrontLiteralReadFrame
 AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload AguaLFrontSevenSourceState AguaLFrontEightSourceState AguaLFrontSevenAuxiliaryFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_const_literal_graph graph persistent scratch fuel s index a b c returned final:
 PoolOK(heap s)->LiteralPoolBounded(heap s)->LiteralGraphStore graph(heap s)persistent scratch->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_expr"[W 15;index;a;b;c]s=Ok(returned,final)->
 LiteralGraphStore graph(heap final)persistent scratch.
Proof.
 intros Pool Bounds Store Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 destruct(checker_apply_expr_accepted fuel s(W 15)index a b c returned final Run)
 as(Returned & IndexAllowed & FreshRun & nodeValues & built & putValues & NodeRun & Fit & PutRun).
 pose proof(checker_front_expr_id_frame "expr_put" fuel[index;hd(W 0)nodeValues]built putValues final ltac:(vm_compute;tauto)PutRun)as[_ IdFrame].
 apply(expr_id_literal_graph graph _ _ persistent scratch IdFrame).
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ NodeRun)|].
 destruct(expr_node_const_accepted AguaCheckerSourceProgram fuel "expr_node" "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let" "node_proj" "node_const" "node_lit" "node_lit_str"
 s a b c nodeValues built checker_expr_node_lookup NodeRun)as(constValues & Constant & Projection).
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Constant)|].
 exact(constant_call_literal_graph graph _ _ persistent scratch(checker_node_const_call_frame fuel s a b constValues built Pool Constant)Bounds Store).
Qed.
Theorem checker_apply_eight_literal_graph names levels lists graph persistent scratch fuel s i record tag index a b c returned final handles nameHandles levelHandles st:
 LineOutputWords(heap s)(LRExpr i(eightScanRecord record))tag index a b c->
 EightSourceState names levels lists graph(heap s)handles nameHandles levelHandles st->LiteralGraphStore graph(heap s)persistent scratch->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 LiteralGraphStore graph(heap final)persistent scratch.
Proof.
 intros Payload[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals Run.
 destruct record as[record|nameId ids].
 - destruct Exprs as[nf[lf Exprs]].
   assert(Initial:SevenSourceState names levels(denoteMemoryUniverseList levels(heap s)nf lf)graph(heap s)handles levelHandles st).
   { constructor;try assumption;[exists nf,lf;exact Exprs|exists nameHandles;exact Names]. }
   destruct(checker_apply_seven_source names levels(denoteMemoryUniverseList levels(heap s)nf lf)graph fuel s i record tag index a b c returned final handles levelHandles st Payload Initial Run)
   as(Returned & Locals & graph' & value & st' & Applied & After & NamesEq & LevelsEq & DeclsEq & Frame).
   exact(auxiliary_literal_graph graph _ _ persistent scratch(seven_line_auxiliary _ _ Frame)Literals).
 - change(AguaLFrontSourcePayloadNatural.AguaLFrontSourcePayloadNatural.NaturalValue index i /\
     tag=W 15 /\AguaLFrontSourcePayloadNatural.AguaLFrontSourcePayloadNatural.NaturalValue a nameId /\
     AguaLFrontSourceConstantPayload.AguaLFrontSourceConstantPayload.ListPointer(heap s)b ids)in Payload.
   destruct Payload as[_[Tag _]];subst tag.
   exact(checker_apply_const_literal_graph graph persistent scratch(Datatypes.S fuel)s index a b c returned final Pool LitBounds Literals Run).
Qed.
Print Assumptions checker_apply_const_literal_graph.
Print Assumptions checker_apply_eight_literal_graph.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontEarlierLiteralStore.v').write_text(TEXT)
 print('Generated actual earlier expression literal-store preservation.')
if __name__=='__main__':main()
