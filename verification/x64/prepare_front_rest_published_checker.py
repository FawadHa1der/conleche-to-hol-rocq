#!/usr/bin/env python3
"""Join actual front/suffix execution, ground hoisting, and declaration publication."""
import argparse
from pathlib import Path
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourcePrepareFront SourcePreparation SourcePreparationLength X64Words AguaL AguaLArenaMemory
 AguaLArenaNameGraphExtension AguaLArenaNameLevelState AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontScratchClosed AguaLPrepFrontWriteMeaning AguaLPrepareCandidateMeaning AguaLPrepareOutput AguaLPrepareHoistFrame
 AguaLArenaMemoLayout AguaLHoistMemoRelation AguaLHoistSeenMeaning AguaLRomNamesPins AguaLAllocationFrame
 AguaCheckerReservedNameValues AguaCheckerPrepareFrontRestRetained AguaCheckerPrepareHoistPublished
 AguaCheckerPrepareFrontRest AguaCheckerPrepareWorkspace AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension AguaLArenaNameLevelState
 AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena
 AguaLFrontScratchClosed AguaLPrepFrontWriteMeaning AguaLPrepareCandidateMeaning AguaLPrepareOutput AguaLArenaMemoLayout AguaLHoistMemoRelation
 AguaLHoistSeenMeaning AguaLRomNamesPins AguaLAllocationFrame.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerPrepareAfterZero checkerPrepareAfterRest.
Theorem checker_prepare_front_rest_published names levels lists graph persistent scratch handles nameHandles levelHandles raw
 (prefix suffix:list Declaration) oldNameTable table seen fuel s pre out used signal final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)(prefix++suffix)->readWord(heap s)(tier0 1)(W 1)=W 0->
 U pre=Z.of_nat(List.length prefix)->PreparationWorkspace(heap s)out used(fullDeclarationCount(heap s))->
 (forall index,U index<U(fullDeclarationCount(heap s))->readWord(heap s)(tier0 200)(X64Words.add used index)=W 0)->
 locals s 0%nat=pre->locals s 1%nat=fullDeclarationCount(heap s)->locals s 2%nat=out->locals s 3%nat=used->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)oldNameTable->
 HoistSparseRelation(MemoSchema 75(W 73))(heap s)table->SeenMeaning table seen->
 NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->
 U out+U(fullDeclarationCount(heap s))<=U(frontier(heap s))->U(fullDeclarationCount(heap s))<576460752303423488->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerPrepareAfterZero s=Ok(signal,final)->
 signal=Returned[W 0]/\exists names',NameViewsExtend names names'/\
 TenSourceState names' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)(SourcePreparation.prepare prefix suffix).
Proof.
 intros SourceState Params Arena Flag Pre Geometry Zero LocalPre LocalCount LocalOut LocalUsed NameTable SeenTable SeenMean Pins Owned Small Run.
 destruct(checker_prepare_front_rest_retained names levels lists graph persistent scratch handles nameHandles levelHandles raw prefix suffix
 fuel s pre out used signal final SourceState Params Arena Flag Pre Geometry Zero LocalPre LocalCount LocalOut LocalUsed Run)
 as(names' & front & remaining & after & emitted & Front & Count & Output & Views & After & AfterParams & AfterArena & AfterFlag & Locals & Frame & Frontier & Tail).
 assert(Bounded:U emitted<=U(fullDeclarationCount(heap s))).
 { pose proof(SourcePreparationLength.front_total prefix suffix)as Bound;rewrite Front in Bound;cbn[fst snd]in Bound.
   rewrite Count,(proj1 Arena);apply Nat2Z.inj_le;exact Bound. }
 assert(AfterNameTable:HoistSparseRelation(MemoSchema 76(W 75))(heap after)oldNameTable).
 { exact(AguaLPrepareHoistFrame.names _ _ _ Frame NameTable). }
 assert(AfterSeenTable:HoistSparseRelation(MemoSchema 75(W 73))(heap after)table).
 { exact(AguaLPrepareHoistFrame.seen _ _ _ Frame SeenTable). }
 assert(AfterPins:NamesPinned(heap after)(W 1)checkerReservedPrimaryNames).
 { eapply(AguaLPrepareHoistFrame.pins names names' levels levels(heap s)(heap after));try exact Frame;try exact Views;try exact Pins.
   - exact(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ SourceState)).
   - exact(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ After)). }
 assert(Closed:AguaLArenaNameGraph.AguaLArenaNameGraph.nameScratchOpen names'=false).
 { exact(source_name_scratch_closed names' levels lists graph persistent scratch(heap after)handles nameHandles levelHandles raw After AfterFlag). }
 assert(AfterOwned:U out+U emitted<=U(frontier(heap after)))by(rewrite Frontier;lia).
 assert(AfterSmall:U emitted<576460752303423488)by lia.
 destruct(checker_prepare_hoist_published names' levels lists graph persistent scratch handles nameHandles levelHandles raw(prefix++suffix)
 out emitted(front++remaining)oldNameTable table seen fuel(setLoc after 5 emitted)signal final
 After Closed AfterParams AfterArena Output Count AfterNameTable AfterSeenTable SeenMean AfterPins AfterOwned AfterSmall
 ltac:(cbn[locals setLoc];rewrite Locals;cbn[locals setLoc];exact LocalOut)eq_refl Tail)
 as[Signal[FinalState[FinalParams FinalArena]]].
 split;[exact Signal|exists names';split;[exact Views|split;[exact FinalState|split;[exact FinalParams|]]]].
 unfold SourcePreparation.prepare,SourcePreparation.prepareD;rewrite Front.
 destruct(SourcePreparation.hoist(front++remaining))as[output moved];cbn[fst SourcePreparation.declarations]in FinalArena|-*;exact FinalArena.
Qed.
Print Assumptions checker_prepare_front_rest_published.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepareFrontRestPublished.v').write_text(TEXT)
 print('Generated actual preparation front/suffix through published source output; not compiled.')
if __name__=='__main__':main()
