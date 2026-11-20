#!/usr/bin/env python3
"""Derive initial expression invariants through the actual front_init execution."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaExprGraph AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameLevelState AguaLFrontExprReady AguaLFrontInitialTables AguaLFrontInitialExprReady AguaLFrontInitExprReady
 AguaCheckerTable AguaCheckerCapacityStage AguaCheckerArenaStorage AguaCheckerInitialLevelStores
 AguaCheckerFrontInitialBindings AguaCheckerFrontInitState AguaCheckerFrontIdEffects
 AguaCheckerNullaryFind AguaCheckerNullaryPush AguaCheckerNullaryIntern AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaExprGraph AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameLevelState AguaLFrontExprReady AguaLFrontInitialTables AguaLFrontInitialExprReady AguaLFrontInitExprReady.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_expr_dense_slot:In(CapacitySlot(tier0 66)false)checkerCapacitySlots.
Proof. apply checker_front_slot_membership;vm_compute;reflexivity. Qed.
Local Opaque checkerTable checkerCapacitySlots AguaCheckerSourceProgram exec invoke.
Theorem checker_initial_expr_ready input pins mode value:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 ExprReady emptyExprGraph[](presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30).
Proof.
 intro Caps;apply empty_expr_ready.
 - exact(proj1(proj2(checker_initial_arena_storage input pins mode value Caps))).
 - apply presized_front_table with(slots:=checkerCapacitySlots);
   try exact checker_expr_dense_slot;try exact Caps;vm_compute;intuition discriminate.
Qed.
Theorem checker_front_init_expr_ready expressions handles names levels fuel s returned final:
 ExprReady expressions handles(heap s)->NameLevelState names levels(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]s=Ok(returned,final)->
 returned=[W 0] /\ locals final=locals s /\ ExprReady expressions handles(heap final).
Proof.
 intros Ready Initial Run;exact(front_init_invoke_expr_ready expressions handles names levels checkerFrontIdCalls
 AguaCheckerSourceProgram fuel "front_init" "intern_nanon" "nanon_find" "nanon_push" checker_nanon_push_growth
 "intern_zero" "zero_find" "zero_push" checker_zero_push_growth "name_put" "level_put"s returned final
 Ready Initial checker_front_id_closed eq_refl eq_refl
 checker_nanon_find_lookup checker_nanon_push_lookup checker_intern_nanon_lookup
 checker_zero_find_lookup checker_zero_push_lookup checker_intern_zero_lookup checker_front_init_lookup Run).
Qed.
Theorem checker_front_initialized_expr input pins mode value saved fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)=Ok(returned,final)->
 returned=[W 0] /\ locals final=saved /\ ExprReady emptyExprGraph[](heap final).
Proof.
 intros Caps Run;exact(checker_front_init_expr_ready emptyExprGraph[]emptyNameGraph emptyLevelGraph fuel
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)returned final
 (checker_initial_expr_ready input pins mode value Caps)(checker_initial_name_level_state input pins mode value Caps)Run).
Qed.
Print Assumptions checker_initial_expr_ready.
Print Assumptions checker_front_initialized_expr.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInitializedExpr.v').write_text(TEXT)
 print('Generated actual initializer establishing expression records, bvar store and source table.')
if __name__=='__main__':main()
