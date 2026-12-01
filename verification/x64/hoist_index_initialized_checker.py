#!/usr/bin/env python3
"""Initialize the actual name memo and build exactly the source declaration index."""
import argparse
from pathlib import Path

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLPrepareOutput AguaLPrepareOutputArray
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistSourceState AguaLHoistSourceIndex
 AguaCheckerHoistMemoClear AguaCheckerHoistIndexFrame AguaCheckerHoistIndexGo AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaNameGraph AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLPrepareOutput AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistSourceState AguaLHoistSourceIndex.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_index_initialized names levels lists graph persistent scratch handles nameHandles levelHandles st declarations
 fuelClear fuelIndex s cleared final clearValues indexValues out count output table:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->nameScratchOpen names=false->ParamReady(heap s)->
 FullDeclarationArena levels(heap s)declarations->PreparationOutput(heap s)out(W 0)declarations output->U count=Z.of_nat(List.length output)->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuelClear)"hn_clear"[]s=Ok(clearValues,cleared)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuelIndex)"hoist_index_go"[out;count;W 0]cleared=Ok(indexValues,final)->
 clearValues=[W 0]/\indexValues=[W 0]/\locals final=locals s/\
 exists table',HoistSparseRelation(MemoSchema 76(W 75))(heap final)table'/\
 IndexMeaning(heap final)table'(SourceHoistIndex.build output)/\HoistFrame(heap s)(heap final)/\
 words(heap final)(tier0 200)=words(heap s)(tier0 200)/\readWord(heap final)(tier0 1)(W 200)=readWord(heap s)(tier0 1)(W 200).
Proof.
 intros State Closed Ready Arena Output Count Relation Clear Index.
 destruct(checker_hn_clear_source fuelClear s clearValues cleared table Relation Clear)as[ClearValues[ClearLocals[Empty ClearFrame]]].
 destruct(checker_hoist_index_frame "hn_clear" fuelClear[]s clearValues cleared checker_hoist_index_hn_clear_member Clear)
 as[ClearRows[ClearParams[ClearWorkspace[ClearFrontier ClearBytes]]]].
 pose proof(hoist_source names levels lists graph persistent scratch(heap s)(heap cleared)handles nameHandles levelHandles st State ClearFrame)as StateCleared.
 pose proof(hoist_parameters(heap s)(heap cleared)ClearFrame Ready)as ReadyCleared.
 pose proof(hoist_declarations names levels lists graph persistent scratch(heap s)(heap cleared)handles nameHandles levelHandles st declarations State ClearFrame Ready Arena)as ArenaCleared.
 pose proof(AguaLPrepareOutputArray.frame output(heap s)(heap cleared)out(W 0)declarations ClearWorkspace Output)as OutputCleared.
 assert(Bound:U(W 0)<=U count)by(change(0<=U count);exact(proj1(U_range count))).
 assert(Length:Z.of_nat(List.length output)=U count-U(W 0))by(change(Z.of_nat(List.length output)=U count-0);lia).
 destruct(checker_hoist_index_go_source names levels lists graph persistent scratch handles nameHandles levelHandles st declarations
 fuelIndex cleared out count(W 0)0%nat[](fun _=>None)output indexValues final eq_refl Bound Length StateCleared Closed ReadyCleared ArenaCleared OutputCleared Empty
 (AguaLHoistSourceIndex.empty(heap cleared))Index)as[IndexValues[IndexLocals[table'[Result[Meaning IndexFrame]]]]].
 destruct(checker_hoist_index_frame "hoist_index_go" fuelIndex[out;count;W 0]cleared indexValues final checker_hoist_index_hoist_index_go_member Index)
 as[IndexRows[IndexParams[IndexWorkspace[IndexFrontier IndexBytes]]]].
 split;[exact ClearValues|split;[exact IndexValues|split;[rewrite IndexLocals;exact ClearLocals|]]].
 exists table';split;[exact Result|split;[exact Meaning|split]].
 - exact(AguaLHoistFrame.trans(heap s)(heap cleared)(heap final)ClearFrame IndexFrame).
 - split;[rewrite IndexWorkspace;exact ClearWorkspace|rewrite IndexFrontier;exact ClearFrontier].
Qed.
Print Assumptions checker_hoist_index_initialized.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistIndexInitialized.v').write_text(text)
 print('Generated original clear plus complete source-index initialization theorem.')
if __name__=='__main__':main()
