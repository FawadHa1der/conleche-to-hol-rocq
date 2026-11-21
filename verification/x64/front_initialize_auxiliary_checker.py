#!/usr/bin/env python3
"""Derive complete auxiliary expression stores through actual front_init."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaSchemas AguaLArenaExprGraph AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameLevelState
 AguaLFrontAuxiliaryInvariant AguaLFrontInitialAuxiliaryFrames AguaLArenaUniverseListGraph AguaLFrontInitInvariant
 AguaCheckerTable AguaCheckerCapacityStage AguaCheckerArenaStorage AguaCheckerInitialLevelStores
 AguaCheckerFrontInitState AguaCheckerFrontIdEffects AguaCheckerNullaryFind AguaCheckerNullaryPush
 AguaCheckerNullaryIntern AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaSchemas AguaLArenaExprGraph AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameLevelState
 AguaLFrontAuxiliaryInvariant AguaLFrontInitialAuxiliaryFrames AguaLArenaUniverseListGraph AguaLFrontInitInvariant.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque checkerTable checkerCapacitySlots AguaCheckerSourceProgram exec invoke.
Theorem checker_initial_expr_auxiliary input pins mode value:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 ExprAuxiliary emptyUniverseListGraph emptyExprGraph(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30).
Proof. intro Caps;apply empty_expr_auxiliary;exact(proj1(proj2(checker_initial_arena_storage input pins mode value Caps))). Qed.
Theorem checker_front_init_expr_auxiliary lists graph names levels fuel s returned final:
 ExprAuxiliary lists graph(heap s)->NameLevelState names levels(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]s=Ok(returned,final)->
 returned=[W 0] /\ locals final=locals s /\ ExprAuxiliary lists graph(heap final).
Proof.
 intros Store Initial Run;apply(front_init_invoke_invariant(ExprAuxiliary lists graph)names levels checkerFrontIdCalls
 AguaCheckerSourceProgram fuel "front_init" "intern_nanon" "nanon_find" "nanon_push" checker_nanon_push_growth
 "intern_zero" "zero_find" "zero_push" checker_zero_push_growth "name_put" "level_put"s returned final).
 - exact Store.
 - intros a b Frame Before;apply expr_auxiliary_frame with(m:=a);[apply nullary_auxiliary_frame with(c:=CAnon);[left;reflexivity|exact Frame]|exact Before].
 - intros a b Frame Before;apply expr_auxiliary_frame with(m:=a);[apply nullary_auxiliary_frame with(c:=CZero);[right;reflexivity|exact Frame]|exact Before].
 - intros a b Frame Before;apply expr_auxiliary_frame with(m:=a);[apply front_id_auxiliary_frame;exact Frame|exact Before].
 - exact Initial.
 - exact checker_front_id_closed.
 - reflexivity.
 - reflexivity.
 - exact checker_nanon_find_lookup.
 - exact checker_nanon_push_lookup.
 - exact checker_intern_nanon_lookup.
 - exact checker_zero_find_lookup.
 - exact checker_zero_push_lookup.
 - exact checker_intern_zero_lookup.
 - exact checker_front_init_lookup.
 - exact Run.
Qed.
Theorem checker_front_initialized_expr_auxiliary input pins mode value saved fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)=Ok(returned,final)->
 returned=[W 0] /\ locals final=saved /\ ExprAuxiliary emptyUniverseListGraph emptyExprGraph(heap final).
Proof.
 intros Caps Run;exact(checker_front_init_expr_auxiliary emptyUniverseListGraph emptyExprGraph emptyNameGraph emptyLevelGraph fuel
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)returned final
 (checker_initial_expr_auxiliary input pins mode value Caps)(checker_initial_name_level_state input pins mode value Caps)Run).
Qed.
Print Assumptions checker_front_initialized_expr_auxiliary.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);target=a.output/'AguaCheckerFrontInitializedAuxiliary.v'
 target.write_text(TEXT)
 print('Generated actual initializer establishing complete auxiliary expression stores.')
if __name__=='__main__':main()
