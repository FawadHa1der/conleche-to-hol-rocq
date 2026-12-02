#!/usr/bin/env python3
"""Compose the literal complete prepare_prelude invocation with exact source prepare."""
import argparse
from pathlib import Path
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourcePreparation X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension
 AguaLArenaNameLevelState AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena
 AguaLPrepareInitialState AguaLPrepareHoistFrame AguaLPrepFrontWriteMeaning AguaLArenaMemoLayout AguaLHoistMemoRelation
 AguaLHoistSeenMeaning AguaLRomNamesPins AguaLAllocationFrame AguaCheckerReservedNameValues AguaCheckerPreparePreludeHead
 AguaCheckerPrepareWorkspaceRetained AguaCheckerPrepareFrontRestPublished AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension AguaLArenaNameLevelState AguaLFrontEightSourceState
 AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLPrepFrontWriteMeaning AguaLArenaMemoLayout
 AguaLHoistMemoRelation AguaLHoistSeenMeaning AguaLRomNamesPins AguaLAllocationFrame.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_prepare_complete_source names levels lists graph persistent scratch handles nameHandles levelHandles raw
 (prefix suffix:list Declaration) oldNameTable table seen fuel s values final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->ParamReady(heap s)->
 FullDeclarationArena levels(heap s)(prefix++suffix)->readWord(heap s)(tier0 1)(W 1)=W 0->
 U(readWord(heap s)(tier0 1)(W 240))=Z.of_nat(List.length prefix)->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)oldNameTable->
 HoistSparseRelation(MemoSchema 75(W 73))(heap s)table->SeenMeaning table seen->
 NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prepare_prelude"[]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\exists names',NameViewsExtend names names'/\
 TenSourceState names' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)(SourcePreparation.prepare prefix suffix).
Proof.
 intros SourceState Params Arena Flag Prefix NameTable SeenTable SeenMean Pins Run.
 destruct(checker_prepare_prelude_head fuel s values final Run)
 as(k & signal & last & pre & count & Fuel & Values & Final & Pre & Count & Order & CheckedSmall & Body).
 destruct(checker_prepare_workspace_retained k(setLoc(setLoc(State(heap s)(localsInit[]))0 pre)1 count)count signal last eq_refl Body)
 as(out & used & first & allocated & cleared & Call1 & Call2 & Call3 & Out & Adjacent & Small & Room & Frame1 & Frame2 & Frame3 & Zero & Outside & HoistFrame & Frontier & WorkspaceSize & Local0 & Local1 & Local2 & Local3 & Tail).
 cbn[heap setLoc locals]in Out,Room,Frame1,Outside,HoistFrame,WorkspaceSize,Local0.
 destruct(AguaLPrepareInitialState.source names levels lists graph persistent scratch(heap s)(heap first)(heap allocated)(heap cleared)
 handles nameHandles levelHandles raw(prefix++suffix)SourceState Params Arena Flag Frame1 Frame2 Frame3)
 as[ClearedState[ClearedParams[ClearedArena[ClearedFlag ClearedCount]]]].
 assert(ActualCount:fullDeclarationCount(heap cleared)=count)by(rewrite ClearedCount;exact(eq_sym Count)).
 assert(Geometry:PreparationWorkspace(heap cleared)out used(fullDeclarationCount(heap cleared))).
 { unfold PreparationWorkspace;rewrite ActualCount,WorkspaceSize;repeat split;lia. }
 assert(ClearedNameTable:HoistSparseRelation(MemoSchema 76(W 75))(heap cleared)oldNameTable).
 { exact(AguaLPrepareHoistFrame.names _ _ _ HoistFrame NameTable). }
 assert(ClearedSeenTable:HoistSparseRelation(MemoSchema 75(W 73))(heap cleared)table).
 { exact(AguaLPrepareHoistFrame.seen _ _ _ HoistFrame SeenTable). }
 assert(ClearedPins:NamesPinned(heap cleared)(W 1)checkerReservedPrimaryNames).
 { eapply(AguaLPrepareHoistFrame.pins names names levels levels(heap s)(heap cleared));try exact HoistFrame;try exact Pins.
   - exact(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ SourceState)).
   - exact(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ ClearedState)).
   - cbv[NameViewsExtend];intros;assumption. }
 assert(Owned:U out+U(fullDeclarationCount(heap cleared))<=U(frontier(heap cleared))).
 { rewrite ActualCount,Frontier;pose proof(U_range count);lia. }
 destruct(checker_prepare_front_rest_published names levels lists graph persistent scratch handles nameHandles levelHandles raw prefix suffix
 oldNameTable table seen k(setLoc cleared 4(W 0))pre out used signal last ClearedState ClearedParams ClearedArena ClearedFlag
 ltac:(rewrite Pre;exact Prefix)Geometry ltac:(cbn[heap setLoc];rewrite ActualCount;exact Zero)
 Local0 ltac:(cbn[locals setLoc heap];rewrite ActualCount;exact Local1)Local2 Local3
 ClearedNameTable ClearedSeenTable SeenMean ClearedPins Owned ltac:(cbn[heap setLoc];rewrite ActualCount;exact CheckedSmall)Tail)
 as[Signal[names'[Views[LastState[LastParams LastArena]]]]].
 subst signal;split;[rewrite Values;reflexivity|split;[rewrite Final;reflexivity|]].
 exists names';split;[exact Views|rewrite Final;cbn[heap];exact(conj LastState(conj LastParams LastArena))].
Qed.
Print Assumptions checker_prepare_complete_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepareCompleteSource.v').write_text(TEXT)
 print('Generated full literal preparation to exact source output with derived count bounds; not compiled.')
if __name__=='__main__':main()
