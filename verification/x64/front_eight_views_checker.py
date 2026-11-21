#!/usr/bin/env python3
"""Recover both list and expression graph extension from the actual eight-case execution."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend ScanTypes X64Words AguaL AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload
 AguaLArenaNameLevelState AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation AguaLArenaUniverseListSyntax
 AguaLArenaUniverseListObservedEquivalent AguaLArenaExprObservation AguaLArenaExprBvarExtension AguaLArenaExprObservedEquivalent
 AguaLFrontSevenSourceState AguaLFrontEightSourceState AguaLFrontSevenLineFrame AguaLFrontSevenAuxiliaryFrame AguaLFrontSevenAuxiliaryResources
 AguaCheckerSourceProgram AguaCheckerFrontSevenSourceState AguaCheckerFrontConstantSevenApply AguaCheckerFrontSevenViews.
Import ListNotations ScanTypes X64Words AguaL AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload
 AguaLArenaNameLevelState AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation AguaLArenaUniverseListSyntax
 AguaLArenaUniverseListObservedEquivalent AguaLArenaExprObservation AguaLArenaExprBvarExtension AguaLArenaExprObservedEquivalent
 AguaLFrontSevenSourceState AguaLFrontEightSourceState AguaLFrontSevenLineFrame AguaLFrontSevenAuxiliaryFrame AguaLFrontSevenAuxiliaryResources.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_eight_views names levels lists graph fuel s i record tag index a b c returned final handles nameHandles levelHandles st afterLists afterGraph:
 LineOutputWords(heap s)(LRExpr i(eightScanRecord record))tag index a b c->
 EightSourceState names levels lists graph(heap s)handles nameHandles levelHandles st->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 UniverseListsObserved afterLists(heap final)->ExprObserved afterGraph(heap final)->
 UniverseListViewsExtend lists afterLists/\ExprViewsExtend graph afterGraph.
Proof.
 intros Payload[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Size Run ListsAfter GraphAfter.
 destruct record as[record|nameId ids].
 - pose proof(checker_apply_seven_views graph(Datatypes.S fuel)s i record tag index a b c returned final afterGraph
   Payload Observed Stores Run GraphAfter)as ExprExtend.
   destruct Exprs as[nf[lf Exprs]].
   assert(Initial:SevenSourceState names levels(denoteMemoryUniverseList levels(heap s)nf lf)graph(heap s)handles levelHandles st).
   { constructor;try assumption;[exists nf,lf;exact Exprs|exists nameHandles;exact Names]. }
   destruct(checker_apply_seven_source names levels(denoteMemoryUniverseList levels(heap s)nf lf)graph fuel s i record tag index a b c returned final handles levelHandles st Payload Initial Run)
   as(Returned & Locals & next & value & st' & Applied & After & NamesEq & LevelsEq & DeclsEq & Frame).
   pose proof(auxiliary_list_columns _ _ _ _ _(seven_line_auxiliary _ _ Frame)Lists)as Retained.
   split;[exact(observed_universe_list_extend lists afterLists(heap final)(universe_list_store_observed lists _ (proj1 Retained))ListsAfter)|exact ExprExtend].
 - change(AguaLFrontSourcePayloadNatural.AguaLFrontSourcePayloadNatural.NaturalValue index i /\
     tag=W 15 /\AguaLFrontSourcePayloadNatural.AguaLFrontSourcePayloadNatural.NaturalValue a nameId /\
     AguaLFrontSourceConstantPayload.AguaLFrontSourceConstantPayload.ListPointer(heap s)b ids)in Payload.
   destruct Payload as[Index[Tag[Natural Pointer]]];subst tag.
   destruct(checker_apply_const_seven_source names levels lists graph(Datatypes.S fuel)s index a b c i nameId ids returned final
   nameHandles(st_names st)levelHandles(st_levels st)handles(st_exprs st)
   Pool NameBounds Shared Names Levels ListBounds Lists Stores LitBounds Observed Consts Exprs Size Index Natural Pointer Run)
   as(Returned & Locals & IndexEq & Fresh & Pool' & Shared' & NameBounds' & Names' & Levels' & ListBounds' & LitBounds' & nextLists & nextGraph & value & name & us & Lists' & ListObserved & ListExtend & Stores' & Observed' & Consts' & GraphExtend & NameGet & ListGet & Exprs').
   split.
   + intros h values Read;apply(observed_universe_list_extend nextLists afterLists(heap final)ListObserved ListsAfter),ListExtend;exact Read.
   + intros h node Read;apply(observed_expr_extend nextGraph afterGraph(heap final)Observed' GraphAfter),GraphExtend;exact Read.
Qed.
Print Assumptions checker_apply_eight_views.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontEightViews.v').write_text(TEXT)
 print('Generated actual eight-case execution preservation of all old list and expression views.')
if __name__=='__main__':main()
