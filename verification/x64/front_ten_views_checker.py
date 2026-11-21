#!/usr/bin/env python3
"""Recover old-list and old-expression retention across all ten actual source constructors."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import ScanTypes X64Words AguaL AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaExprObservation AguaLArenaExprBvarExtension AguaLFrontTenSourceState AguaLFrontTenSourceRecord
 AguaLFrontNatSpanLineResultPayload AguaCheckerSourceProgram AguaCheckerFrontEightViews AguaCheckerFrontLiteralViews.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaExprObservation AguaLArenaExprBvarExtension AguaLFrontTenSourceState AguaLFrontTenSourceRecord AguaLFrontNatSpanLineResultPayload.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_ten_views names levels lists graph persistent scratch fuel s i record tag index a b c returned final
 handles nameHandles levelHandles st afterLists afterGraph:
 NatSpanOutputWords(heap s)(LRExpr i(tenScanRecord record))tag index a b c->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 UniverseListsObserved afterLists(heap final)->ExprObserved afterGraph(heap final)->
 UniverseListViewsExtend lists afterLists/\ExprViewsExtend graph afterGraph.
Proof.
 intros Payload State Size Run ListsAfter GraphAfter;destruct record as[record|literal].
 - exact(checker_apply_eight_views names levels lists graph fuel s i record tag index a b c returned final
   handles nameHandles levelHandles st afterLists afterGraph(natspan_eight_payload _ _ _ _ _ _ _ _ Payload)
   (ten_earlier _ _ _ _ _ _ _ _ _ _ _ State)ltac:(lia)Run ListsAfter GraphAfter).
 - destruct(natspan_literal_payload _ _ _ _ _ _ _ _ Payload)as[Index[Tag Span]];subst tag.
   exact(checker_apply_literal_views literal names levels lists graph persistent scratch(Datatypes.S fuel)s index a b c returned final
   handles nameHandles levelHandles st afterLists afterGraph State Size Span Run ListsAfter GraphAfter).
Qed.
Print Assumptions checker_apply_ten_views.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontTenViews.v').write_text(TEXT)
 print('Generated all-ten actual expression preservation of prior concrete graph views.')
if __name__=='__main__':main()
