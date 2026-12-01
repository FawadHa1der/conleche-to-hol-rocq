#!/usr/bin/env python3
"""Construct every initial frontend resource from the actual checked loaded heap."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables AguaLPresizeFrame
 AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaExprGraph AguaLArenaUniverseListGraph AguaLArenaNameLevelState
 AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaMemory AguaLArenaInitialStore
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontFullMemoryExprTable AguaLFrontDecodedIds AguaLFrontInitialLiteralGraph
 AguaLFrontExprReady AguaLFrontAuxiliaryInvariant AguaLFrontResetState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLFrontScratchClosed
 AguaCheckerTable AguaCheckerCapacityStage AguaCheckerArenaStorage AguaCheckerInitialLevelStores AguaCheckerFrontInitialBindings
 AguaCheckerFrontInitializedExpr AguaCheckerFrontInitializedTripleStores AguaCheckerFrontInitializedAuxiliary AguaCheckerFrontInitializedLiteralGraph
 AguaCheckerFrontInitializedParams AguaCheckerFrontInitializedScratch AguaCheckerFrontInitializedWorkSmall.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables AguaLPresizeFrame
 AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaExprGraph AguaLArenaUniverseListGraph AguaLArenaNameLevelState
 AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaMemory AguaLArenaInitialStore
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontFullMemoryExprTable AguaLFrontDecodedIds AguaLFrontInitialLiteralGraph
 AguaLFrontExprReady AguaLFrontAuxiliaryInvariant AguaLFrontResetState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLFrontScratchClosed.
Unset Implicit Arguments.
Local Opaque checkerTable checkerCapacitySlots.
Theorem checker_presized_ten_source input pins mode value:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 let m:=presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30 in
 TenSourceState emptyNameGraph emptyLevelGraph emptyUniverseListGraph emptyExprGraph emptyLiteralRaw emptyLiteralRaw m[][][](clearedSourceState StateD_init)/\
 ParamReady m/\FullDeclarationArena emptyLevelGraph m[]/\
 readWord m(tier0 1)(W 1)=W 0/\WorkSmall m 70/\WorkSmall m 71.
Proof.
 intro Caps;cbn zeta.
 pose proof(checker_initial_name_level_state input pins mode value Caps)as Shared.
 destruct(checker_initial_id_tables input pins mode value Caps)as[Names Levels].
 destruct(checker_initial_expr_ready input pins mode value Caps)as[Observed[Bvars Exprs]].
 pose proof(checker_initial_triple_stores input pins mode value Caps)as Stores.
 destruct(checker_initial_expr_auxiliary input pins mode value Caps)as[ListBounds LiteralBounds Lists Constants].
 pose proof(checker_initial_literal_graph input pins mode value Caps)as Literals.
 split.
 - constructor;[constructor|exact Literals].
   + exact Shared.
   + apply presized_pool with(slots:=checkerCapacitySlots);first[discriminate|exact Caps].
   + apply initial_name_pool_bounded,checker_initial_arena_storage;exact Caps.
   + exact LiteralBounds.
   + exact ListBounds.
   + exact Lists.
   + exact Observed.
   + exact Stores.
   + exact Constants.
   + exists 0%nat,0%nat;split;[exact Exprs|constructor].
   + split;[exact(state_levels _ _ _ Shared)|split;[exact Levels|constructor]].
   + split;[exact Names|constructor].
 - split;[exact(checker_initial_params input pins mode value Caps)|split].
   + apply full_declaration_arena_empty;unfold fullDeclarationCount;apply presized_read_untouched;simpl;intuition discriminate.
   + split;[apply presized_scratch_flag|exact(checker_presized_work_small input pins mode value Caps)].
Qed.
Print Assumptions checker_presized_ten_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontPresizedTenSource.v').write_text(TEXT)
 print('Generated complete checked presized frontend resources before reserved pins.')
if __name__=='__main__':main()
