#!/usr/bin/env python3
"""Derive complete simultaneous triple expression stores through actual front_init."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaSchemas AguaLArenaExprGraph AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameLevelState
 AguaLFrontTripleExprStores AguaLFrontInitialTripleStores AguaLFrontInitialTripleStores AguaLFrontInitInvariant
 AguaCheckerTable AguaCheckerCapacityStage AguaCheckerArenaStorage AguaCheckerInitialLevelStores
 AguaCheckerFrontInitState AguaCheckerFrontIdEffects AguaCheckerNullaryFind AguaCheckerNullaryPush
 AguaCheckerNullaryIntern AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaSchemas AguaLArenaExprGraph AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameLevelState
 AguaLFrontTripleExprStores AguaLFrontInitialTripleStores AguaLFrontInitialTripleStores AguaLFrontInitInvariant.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque checkerTable checkerCapacitySlots AguaCheckerSourceProgram exec invoke.
Theorem checker_initial_triple_stores input pins mode value:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 TripleExprStores emptyExprGraph(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30).
Proof. intro Caps;apply empty_triple_stores;exact(proj1(proj2(checker_initial_arena_storage input pins mode value Caps))). Qed.
Theorem checker_front_init_triple_stores graph names levels fuel s returned final:
 TripleExprStores graph(heap s)->NameLevelState names levels(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]s=Ok(returned,final)->
 returned=[W 0] /\ locals final=locals s /\ TripleExprStores graph(heap final).
Proof.
 intros Store Initial Run;apply(front_init_invoke_invariant(TripleExprStores graph)names levels checkerFrontIdCalls
 AguaCheckerSourceProgram fuel "front_init" "intern_nanon" "nanon_find" "nanon_push" checker_nanon_push_growth
 "intern_zero" "zero_find" "zero_push" checker_zero_push_growth "name_put" "level_put"s returned final).
 - exact Store.
 - intros a b Frame Before;apply triple_stores_nullary with(c:=CAnon)(m:=a);[left;reflexivity|exact Frame|exact Before].
 - intros a b Frame Before;apply triple_stores_nullary with(c:=CZero)(m:=a);[right;reflexivity|exact Frame|exact Before].
 - exact(triple_stores_name_level_id graph).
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
Theorem checker_front_initialized_triple_stores input pins mode value saved fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)=Ok(returned,final)->
 returned=[W 0] /\ locals final=saved /\ TripleExprStores emptyExprGraph(heap final).
Proof.
 intros Caps Run;exact(checker_front_init_triple_stores emptyExprGraph emptyNameGraph emptyLevelGraph fuel
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)returned final
 (checker_initial_triple_stores input pins mode value Caps)(checker_initial_name_level_state input pins mode value Caps)Run).
Qed.
Print Assumptions checker_front_initialized_triple_stores.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);target=a.output/'AguaCheckerFrontInitializedTripleStores.v'
 if target.exists():raise ValueError('refusing overwrite '+str(target))
 target.write_text(TEXT)
 print('Generated actual initializer establishing complete simultaneous triple expression stores.')
if __name__=='__main__':main()
