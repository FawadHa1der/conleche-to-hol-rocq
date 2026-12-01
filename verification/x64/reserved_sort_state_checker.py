#!/usr/bin/env python3
"""Retain the complete frontend and derive exact source sort semantics from the real call."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaNameLevelState AguaLArenaExtraConstructorFrame AguaLArenaExprGraph AguaLArenaExprBvarExtension
 AguaLArenaExprDenotation AguaLArenaExprPhysicalReadback AguaLArenaExprSyntax AguaLArenaExprMeaningExtension
 AguaLArenaSortCallSevenStores AguaLArenaSortCallProtected AguaLFrontSevenStoreUpdates AguaLArenaSortStoreFrames
 AguaLFrontLevelMeaning AguaLFrontFullMemoryExprTable AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLReservedSortState
 AguaLRomNamePins AguaLRomNamesPins
 AguaCheckerSourceProgram AguaCheckerSourceData AguaCheckerSortIntern AguaCheckerKeyedFind AguaCheckerLevelColumnPush.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaNameLevelState AguaLArenaExtraConstructorFrame AguaLArenaExprGraph AguaLArenaExprBvarExtension
 AguaLArenaExprDenotation AguaLArenaExprPhysicalReadback AguaLArenaExprSyntax AguaLArenaExprMeaningExtension
 AguaLArenaSortCallSevenStores AguaLArenaSortCallProtected AguaLFrontSevenStoreUpdates AguaLArenaSortStoreFrames
 AguaLFrontLevelMeaning AguaLFrontFullMemoryExprTable AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLReservedSortState
 AguaLRomNamePins AguaLRomNamesPins.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_reserved_sort_state names levels lists graph persistent scratch fuel s key u returned final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 FrontLevelMeaning levels(heap s)key u->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_sort"[key]s=Ok(returned,final)->
 U(hd(W 0)returned)<4294967296->
 locals final=locals s/\exists value graph',returned=[value]/\ExprViewsExtend graph graph'/\
 TenSourceState names levels lists graph' persistent scratch(heap final)handles nameHandles levelHandles st/\
 (exists nf lf,FullMemoryExprMeaning levels graph'(heap final)nf lf value(Syntax.ESort u))/\
 ExtraConstructorFrame CSort 59(heap s)(heap final)/\
 (forall index name,NamePinAt(heap s)index name->NamePinAt(heap final)index name).
Proof.
 intros Before Child Run Fit.
 pose proof Before as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 pose proof(seven_sorts _ _ Stores)as Store.
 pose proof(proj2(sort_call_protected AguaCheckerSourceProgram fuel AguaCheckerSourceData0000 "intern_sort" "sort_find" "sort_push"
 (W 134217728)(W 2281701376)s key(exprScratchOpen graph)(sortRows(persistentExprs graph))(sortRows(scratchExprs graph))returned final
 (proj1 Store)checker_sort_find_keyed_lookup checker_sort_push_complete_lookup checker_intern_sort_complete_lookup Run))as Frame.
 destruct(sort_call_seven_stores graph AguaCheckerSourceData0000 AguaCheckerSourceProgram fuel "intern_sort" "sort_find" "sort_push"
 s key returned final Observed Stores checker_sort_find_keyed_lookup checker_sort_push_complete_lookup checker_intern_sort_complete_lookup Run Fit)
 as(Locals & built & value & Values & BuiltObserved & BuiltStores & BuiltViews & View).
 destruct(reserved_sort_ten_state names levels lists graph built persistent scratch(heap s)(heap final)handles nameHandles levelHandles st
 Before Frame BuiltObserved BuiltStores BuiltViews)as[graph'[Views After]].
 pose proof(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ After))as SharedAfter.
 pose proof(eight_observed _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ After))as ObservedAfter.
 split;[exact Locals|exists value,graph';split;[exact Values|split;[exact Views|split;[exact After|split]]]].
 - destruct(front_level_meaning_names names names levels(heap s)(heap final)key u(state_names _ _ _ Shared)(state_names _ _ _ SharedAfter)
   (fun _ _ Old=>Old)Child)as[nf[lf ChildAfter]].
   exists nf,lf;unfold FullMemoryExprMeaning,FrontExprMeaning;cbn[syntaxToExpr];eapply denotes_sort.
   + rewrite<-(expr_view_readback graph'(heap final)value ObservedAfter);exact View.
   + exact ChildAfter.
 - split;[exact Frame|].
   intros index name Old;exact(name_pins_read_frame names names levels levels(heap s)(heap final)Shared SharedAfter(fun _ _ H=>H)
   ltac:(apply(extra_arrays _ _ _ _ Frame);discriminate)index name Old).
Qed.
Print Assumptions checker_reserved_sort_state.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedSortState.v').write_text(TEXT)
 print('Generated actual sort semantics with complete frontend and name pin retention.')
if __name__=='__main__':main()
