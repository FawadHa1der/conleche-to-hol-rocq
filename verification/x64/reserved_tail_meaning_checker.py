#!/usr/bin/env python3
"""Compose all original guarded reserved constructor calls before their literal pin writes."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage AguaLArenaNameLevelState
 AguaLArenaLevelGraphExtension AguaLArenaExprBvarExtension AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListRelation AguaLArenaUniverseListReadback AguaLArenaUniverseListSyntax
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontLevelMeaning AguaLFrontLevelExtension AguaLFrontFullMemoryExprTable
 AguaLRomNamePins AguaLReservedEmptyList AguaCheckerSourceProgram AguaCheckerReservedNamesPrefix AguaCheckerReservedTailCalls
 AguaCheckerReservedListState AguaCheckerReservedZeroState AguaCheckerReservedSuccState AguaCheckerReservedSortState.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameLevelState
 AguaLArenaLevelGraphExtension AguaLArenaExprBvarExtension AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListRelation AguaLArenaUniverseListReadback AguaLArenaUniverseListSyntax
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontLevelMeaning AguaLFrontLevelExtension AguaLFrontFullMemoryExprTable
 AguaLRomNamePins AguaLReservedEmptyList.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerReservedAfterNames checkerReservedPinWrites.
Theorem checker_reserved_tail_meaning names levels lists graph persistent scratch fuel s signal final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerReservedAfterNames s=Ok(signal,final)->
 exists lists' levels' graph' listValue zeroValue sortValue ready,
 UniverseListViewsExtend lists lists'/\LevelViewsExtend levels levels'/\ExprViewsExtend graph graph'/\
 TenSourceState names levels' lists' graph' persistent scratch(heap ready)handles nameHandles levelHandles st/\
 (forall nf lf,denoteMemoryUniverseList levels'(heap ready)nf lf listValue=Some[])/\
 FrontLevelMeaning levels'(heap ready)zeroValue Syntax.LZero/\
 (exists nf lf,FullMemoryExprMeaning levels' graph'(heap ready)nf lf sortValue(Syntax.ESort(Syntax.LSucc Syntax.LZero)))/\
 (forall index name,NamePinAt(heap s)index name->NamePinAt(heap ready)index name)/\
 locals ready 1=listValue/\locals ready 2=zeroValue/\locals ready 4=sortValue/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerReservedPinWrites ready=Ok(signal,final).
Proof.
 intros Before Run.
 destruct(checker_reserved_tail_calls fuel s signal final Run)
 as(listValues & listAfter & zeroValues & zeroAfter & succValues & succAfter & sortValues & sortAfter & ListCall & ListFit & ZeroCall & ZeroFit & SuccCall & SuccFit & SortCall & SortFit & Writes).
 destruct(checker_reserved_list_state fuel names levels lists graph persistent scratch s listValues listAfter handles nameHandles levelHandles st Before ListCall ListFit)
 as(lists' & listValue & ListValues & ListViews & ListState & ListMeaning & ListPins).
 subst listValues.
 destruct(checker_reserved_zero_state names levels lists' graph persistent scratch fuel(setLocs listAfter[1%nat][listValue])zeroValues zeroAfter handles nameHandles levelHandles st ListState ZeroCall)
 as(ZeroLocals & zeroValue & levels1 & ZeroValues & ZeroViews & ZeroState & ZeroMeaning & ZeroFrame & ZeroPins).
 subst zeroValues;cbn[hd]in SuccCall.
 destruct(checker_reserved_succ_state names levels1 lists' graph persistent scratch fuel(setLocs zeroAfter[2%nat][zeroValue])zeroValue Syntax.LZero succValues succAfter handles nameHandles levelHandles st ZeroState ZeroMeaning SuccCall)
 as(SuccLocals & succValue & levels2 & SuccValues & SuccViews & SuccState & SuccMeaning & SuccFrame & SuccPins).
 subst succValues;cbn[hd]in SortCall.
 destruct(checker_reserved_sort_state names levels2 lists' graph persistent scratch fuel(setLocs succAfter[3%nat][succValue])succValue(Syntax.LSucc Syntax.LZero)sortValues sortAfter handles nameHandles levelHandles st SuccState SuccMeaning SortCall SortFit)
 as(SortLocals & sortValue & graph' & SortValues & SortViews & SortState & SortMeaning & SortFrame & SortPins).
 subst sortValues.
 pose proof(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ ZeroState))as SharedZero.
 pose proof(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ SortState))as SharedSort.
 pose proof(eight_lists _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ ListState))as ListsBefore.
 pose proof(eight_lists _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ SortState))as ListsAfter.
 exists lists',levels2,graph',listValue,zeroValue,sortValue,(setLocs sortAfter[4%nat][sortValue]).
 split;[exact ListViews|split].
 - intros h value datum Old;apply SuccViews,ZeroViews;exact Old.
 - split;[exact SortViews|split;[exact SortState|split]].
   + apply(empty_universe_list_frame levels levels2(heap listAfter)(heap sortAfter)listValue);[|exact(ListMeaning 0%nat 0%nat)].
     rewrite(universe_list_view_readback lists'(heap sortAfter)listValue(universe_list_store_observed lists' _ (proj1 ListsAfter))),
     (universe_list_view_readback lists'(heap listAfter)listValue(universe_list_store_observed lists' _ (proj1 ListsBefore)));reflexivity.
   + split.
     * exact(front_level_meaning_extend names names levels1 levels2(heap zeroAfter)(heap sortAfter)zeroValue Syntax.LZero
       (state_names _ _ _ SharedZero)(state_names _ _ _ SharedSort)(fun _ _ Old=>Old)SuccViews ZeroMeaning).
     * split;[exact SortMeaning|split].
       -- intros index name Old;apply SortPins,SuccPins,ZeroPins,ListPins;exact Old.
       -- split.
          ++ cbn[setLocs setLoc locals Nat.eqb hd tl];rewrite SortLocals;cbn[setLocs setLoc locals Nat.eqb hd tl].
             rewrite SuccLocals;cbn[setLocs setLoc locals Nat.eqb hd tl];rewrite ZeroLocals;reflexivity.
          ++ split.
             ** cbn[setLocs setLoc locals Nat.eqb hd tl];rewrite SortLocals;cbn[setLocs setLoc locals Nat.eqb hd tl].
                rewrite SuccLocals;reflexivity.
             ** split;[reflexivity|exact Writes].
Qed.
Print Assumptions checker_reserved_tail_meaning.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedTailMeaning.v').write_text(TEXT)
 print('Generated complete original reserved constructor sequence with exact final meanings.')
if __name__=='__main__':main()
