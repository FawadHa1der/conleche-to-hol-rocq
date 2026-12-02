#!/usr/bin/env python3
"""Join the actual cleared/rebuilt name index with the initial hoist environment."""
import argparse
from pathlib import Path
TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaUniverseListRelation AguaLArenaUniverseListPhysical
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena
 AguaLPrepareOutput AguaLPrepareOutputArray AguaLHoistMemoRelation AguaLHoistSeenMeaning AguaLHoistFrame
 AguaLHoistSourceState AguaLHoistSourceIndex AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistOrderedInitial
 AguaLHoistNamesFrame AguaLHoistUniverseFrame AguaLHoistExprFrame AguaLHoistPinNamesFrame AguaLAllocationFrame
 AguaLRomNamesPins AguaCheckerHoistMemoClear AguaCheckerHoistIndexFrame AguaCheckerHoistIndexSeenFrame
 AguaCheckerHoistIndexGo AguaCheckerReservedNameValues AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaNameGraph AguaLArenaNameLevelState
 AguaLArenaUniverseListRelation AguaLArenaUniverseListPhysical AguaLFrontTenSourceState AguaLFrontEightSourceState
 AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLPrepareOutput AguaLHoistMemoRelation AguaLHoistSeenMeaning
 AguaLHoistFrame AguaLHoistSourceState AguaLHoistSourceIndex AguaLHoistEnvironment AguaLHoistExecutionState
 AguaLAllocationFrame AguaLRomNamesPins.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_index_ready names levels lists graph persistent scratch handles nameHandles levelHandles st declarations
 fuelClear fuelIndex s cleared final clearValues indexValues order count output oldNameTable table seen:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->nameScratchOpen names=false->ParamReady(heap s)->
 FullDeclarationArena levels(heap s)declarations->PreparationOutput(heap s)order(W 0)declarations output->U count=Z.of_nat(List.length output)->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)oldNameTable->
 HoistSparseRelation(MemoSchema 75(W 73))(heap s)table->SeenMeaning table seen->
 NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->U order+U count<=U(frontier(heap s))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuelClear)"hn_clear"[]s=Ok(clearValues,cleared)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuelIndex)"hoist_index_go"[order;count;W 0](setLoc cleared 2(W 0))=Ok(indexValues,final)->
 clearValues=[W 0]/\indexValues=[W 0]/\locals final=locals(setLoc s 2(W 0))/\
 exists nameTable,
 Environment names levels lists graph nameTable(SourceHoistIndex.build output)order(frontier(heap final))count output(heap final)/\
 Ready graph nameTable table seen(heap final)/\NamesPinned(heap final)(W 1)checkerReservedPrimaryNames/\
 HoistFrame(heap s)(heap final)/\frontier(heap final)=frontier(heap s).
Proof.
 intros State Closed Params Arena Output Count Relation Seen SeenMean Pins Below Clear Index.
 destruct(checker_hn_clear_source fuelClear s clearValues cleared oldNameTable Relation Clear)
  as[ClearValues[ClearLocals[Empty ClearFrame]]].
 destruct(checker_hoist_index_frame "hn_clear" fuelClear[]s clearValues cleared checker_hoist_index_hn_clear_member Clear)
  as[ClearRows[ClearParams[ClearWorkspace[ClearFrontier ClearBytes]]]].
 pose proof(hoist_source names levels lists graph persistent scratch(heap s)(heap cleared)handles nameHandles levelHandles st State ClearFrame)as StateCleared.
 pose proof(hoist_parameters(heap s)(heap cleared)ClearFrame Params)as ParamsCleared.
 pose proof(hoist_declarations names levels lists graph persistent scratch(heap s)(heap cleared)handles nameHandles levelHandles st declarations State ClearFrame Params Arena)as ArenaCleared.
 pose proof(AguaLPrepareOutputArray.frame output(heap s)(heap cleared)order(W 0)declarations ClearWorkspace Output)as OutputCleared.
 assert(Bound:U(W 0)<=U count)by(change(0<=U count);exact(proj1(U_range count))).
 assert(Length:Z.of_nat(List.length output)=U count-U(W 0))by(change(Z.of_nat(List.length output)=U count-0);lia).
 destruct(checker_hoist_index_go_source names levels lists graph persistent scratch handles nameHandles levelHandles st declarations
  fuelIndex(setLoc cleared 2(W 0))order count(W 0)0%nat[](fun _=>None)output indexValues final eq_refl Bound Length
  StateCleared Closed ParamsCleared ArenaCleared OutputCleared Empty(AguaLHoistSourceIndex.empty(heap cleared))Index)
  as[IndexValues[IndexLocals[nameTable[Result[Meaning IndexFrame]]]]].
 cbn[heap setLoc]in IndexFrame.
 destruct(checker_hoist_index_frame "hoist_index_go" fuelIndex[order;count;W 0](setLoc cleared 2(W 0))indexValues final
  checker_hoist_index_hoist_index_go_member Index)as[IndexRows[IndexParams[IndexWorkspace[IndexFrontier IndexBytes]]]].
 cbn[heap setLoc]in IndexWorkspace,IndexFrontier.
 assert(Frame:HoistFrame(heap s)(heap final))by(exact(AguaLHoistFrame.trans _ _ _ ClearFrame IndexFrame)).
 assert(Workspace:words(heap final)(tier0 200)=words(heap s)(tier0 200))by(rewrite IndexWorkspace;exact ClearWorkspace).
 assert(Frontier:frontier(heap final)=frontier(heap s))by(unfold frontier;rewrite IndexFrontier;exact ClearFrontier).
 pose proof State as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 pose proof(state_names _ _ _ Shared)as NameStores.
 pose proof(universe_list_store_observed lists(heap s)(proj1 Lists))as ListsObserved.
 pose proof(AguaLHoistNamesFrame.stores names(heap s)(heap final)Frame NameStores)as FinalNames.
 pose proof(AguaLHoistUniverseFrame.observed lists(heap s)(heap final)Frame ListsObserved)as FinalLists.
 pose proof(AguaLHoistExprFrame.observed graph(heap s)(heap final)Frame Observed)as FinalGraph.
 pose proof(hoist_parameters(heap s)(heap final)Frame Params)as FinalParams.
 pose proof(hoist_declarations names levels lists graph persistent scratch(heap s)(heap final)handles nameHandles levelHandles st declarations State Frame Params Arena)as FinalArena.
 pose proof(AguaLPrepareOutputArray.frame output(heap s)(heap final)order(W 0)declarations Workspace Output)as FinalOutput.
 pose proof(checker_hoist_name_index_seen "hn_clear" fuelClear[]s clearValues cleared table
  checker_hoist_name_index_hn_clear_member ClearFrame Clear Seen)as ClearedSeen.
 pose proof(checker_hoist_name_index_seen "hoist_index_go" fuelIndex[order;count;W 0](setLoc cleared 2(W 0))indexValues final table
  checker_hoist_name_index_hoist_index_go_member IndexFrame Index ClearedSeen)as FinalSeen.
 destruct(checker_hoist_name_index_seen_frame "hn_clear" fuelClear[]s clearValues cleared
  checker_hoist_name_index_hn_clear_member Clear)as[_[ClearPins _]].
 destruct(checker_hoist_name_index_seen_frame "hoist_index_go" fuelIndex[order;count;W 0](setLoc cleared 2(W 0))indexValues final
  checker_hoist_name_index_hoist_index_go_member Index)as[_[IndexPins _]].
 assert(FinalPins:NamesPinned(heap final)(W 1)checkerReservedPrimaryNames).
 { apply(AguaLHoistPinNamesFrame.ordered names(heap s)(heap final)(W 1)checkerReservedPrimaryNames NameStores Frame).
   - rewrite IndexPins;exact ClearPins.
   - exact Pins. }
 split;[exact ClearValues|split;[exact IndexValues|split]].
 - rewrite IndexLocals;cbn[locals setLoc];rewrite ClearLocals;reflexivity.
 - exists nameTable;split.
   + apply(AguaLHoistOrderedInitial.environment names levels lists graph nameTable order(frontier(heap final))count declarations output(heap final));try assumption.
     rewrite Frontier;exact Below.
   + split;[exact(conj FinalSeen(conj SeenMean(conj Result FinalGraph)))|].
     exact(conj FinalPins(conj Frame Frontier)).
Qed.
Print Assumptions checker_hoist_index_ready.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistIndexReady.v').write_text(TEXT)
 print('Generated actual clear/rebuilt name index joined to full hoist environment and retained seen memo; no compiler invoked.')
if __name__=='__main__':main()
