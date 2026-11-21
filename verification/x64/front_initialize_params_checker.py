#!/usr/bin/env python3
"""Construct declaration parameter-vector readiness through actual front_init."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameLevelState AguaLFrontParamPutRoom AguaLFrontInitialParams AguaLFrontInitInvariant
 AguaCheckerTable AguaCheckerCapacityStage AguaCheckerInitialLevelStores AguaCheckerFrontInitState AguaCheckerFrontIdEffects
 AguaCheckerNullaryFind AguaCheckerNullaryPush AguaCheckerNullaryIntern AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
 AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameLevelState AguaLFrontParamPutRoom AguaLFrontInitialParams AguaLFrontInitInvariant.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque checkerTable checkerCapacitySlots AguaCheckerSourceProgram exec invoke.
Theorem checker_initial_params input pins mode value:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 ParamReady(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30).
Proof. intro Caps;apply presized_param_ready with(slots:=checkerCapacitySlots);[vm_compute;intuition discriminate|exact Caps]. Qed.
Theorem checker_front_init_params names levels fuel s returned final:
 ParamReady(heap s)->NameLevelState names levels(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\ParamReady(heap final).
Proof.
 intros Ready Initial Run;apply(front_init_invoke_invariant ParamReady names levels checkerFrontIdCalls
 AguaCheckerSourceProgram fuel "front_init" "intern_nanon" "nanon_find" "nanon_push" checker_nanon_push_growth
 "intern_zero" "zero_find" "zero_push" checker_zero_push_growth "name_put" "level_put"s returned final).
 - exact Ready.
 - intros a b Frame Before;eapply constructor_param_ready;[exact Frame|exact Before].
 - intros a b Frame Before;eapply constructor_param_ready;[exact Frame|exact Before].
 - intros a b Frame Before;eapply front_id_param_ready;[exact Frame|exact Before].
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
Theorem checker_front_initialized_params input pins mode value saved fuel returned final:
 CapacitiesN checkerCapacitySlots(setGlobal(initialHeap checkerTable input pins)mode value)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)=Ok(returned,final)->
 returned=[W 0] /\locals final=saved /\ParamReady(heap final).
Proof.
 intros Caps Run;exact(checker_front_init_params emptyNameGraph emptyLevelGraph fuel
 (State(presizeTablesMem(setGlobal(initialHeap checkerTable input pins)mode value)243 5 28 30)saved)returned final
 (checker_initial_params input pins mode value Caps)(checker_initial_name_level_state input pins mode value Caps)Run).
Qed.
Print Assumptions checker_front_initialized_params.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInitializedParams.v').write_text(TEXT)
    print('Generated original front_init parameter-vector readiness from the loaded checked heap.')
if __name__=='__main__':main()
