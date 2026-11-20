#!/usr/bin/env python3
"""Derive complete initial name/level and pool invariants from real front_init."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Actual front_init preserves the physical pool and constructs its
    semantic tables from the loaded/presized heap. No initial graph or table
    representation invariant is supplied by the caller. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage
 AguaLPresizeTables AguaLPresizeFrame AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaNameGraph
 AguaLArenaLevelGraph AguaLArenaNameLevelState AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontInitPool
 AguaCheckerSourceProgram AguaCheckerTable AguaCheckerCapacityStage AguaCheckerArenaStorage
 AguaCheckerInitialLevelStores AguaCheckerFrontIdEffects AguaCheckerFrontInitState AguaCheckerFrontInitialBindings
 AguaCheckerNullaryFind AguaCheckerNullaryPush AguaCheckerNullaryIntern AguaCheckerByteFrame.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables AguaLPresizeFrame
 AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameLevelState
 AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontInitPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram checkerTable checkerCapacitySlots exec invoke.
Theorem checker_front_init_pool names levels fuel state values final:
 NameLevelState names levels(heap state)->PoolOK(heap state)->NamePoolBounded(heap state)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]state=Ok(values,final)->
 PoolOK(heap final)/\NamePoolBounded(heap final).
Proof.
 intros Initial Pool Bounded Run.
 pose proof(front_init_invoke_pool names levels checkerFrontIdCalls AguaCheckerSourceProgram fuel
 "front_init" "intern_nanon" "nanon_find" "nanon_push" checker_nanon_push_growth
 "intern_zero" "zero_find" "zero_push" checker_zero_push_growth "name_put" "level_put" state values final
 Initial Pool Bounded checker_front_id_closed eq_refl eq_refl checker_nanon_find_lookup checker_nanon_push_lookup
 checker_intern_nanon_lookup checker_zero_find_lookup checker_zero_push_lookup checker_intern_zero_lookup
 checker_front_init_lookup Run)as[PoolFinal[BoundedFinal Rest]];auto.
Qed.
Theorem checker_front_initialized input pins mode value saved fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)=Ok(returned,final)->
 returned=[W 0]/\locals final=saved/\AguaL.bytes(heap final)243=input/\PoolOK(heap final)/\NamePoolBounded(heap final)/\
 exists names levels nameValue levelValue,NameLevelState names levels(heap final)/\
 FrontNameTable(heap final)[(0%nat,nameValue)](st_names StateD_init)/\
 FrontLevelTable levels(heap final)[(0%nat,levelValue)](st_levels StateD_init).
Proof.
 intros Caps Run.
 destruct(checker_front_init_from_presized input pins mode value saved fuel returned final Caps Run)as[Return[Locals Tables]].
 assert(Pool:PoolOK(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)).
 { apply presized_pool with(slots:=checkerCapacitySlots);first[discriminate|exact Caps]. }
 assert(Bounded:NamePoolBounded(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)).
 { apply initial_name_pool_bounded,checker_initial_arena_storage;exact Caps. }
 destruct(checker_front_init_pool emptyNameGraph emptyLevelGraph fuel
(State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved) returned final
 (checker_initial_name_level_state input pins mode value Caps)Pool Bounded Run)as[PoolFinal BoundedFinal].
 split;[exact Return|];split;[exact Locals|];split.
 - rewrite(@checker_source_byte_frame fuel "front_init" [] _ _ _ Run 243%nat).
   cbn[heap];rewrite(header_bytes(presize_tables_header_frame _ 243 5 28 30));reflexivity.
 - split;[exact PoolFinal|];split;assumption.
Qed.
Print Assumptions checker_front_init_pool.
Print Assumptions checker_front_initialized.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 (a.output/'AguaCheckerFrontInitializedPool.v').write_text(TEXT)
 print('Generated physical loaded/presized front_init pool and table composition.')
if __name__=='__main__':main()
