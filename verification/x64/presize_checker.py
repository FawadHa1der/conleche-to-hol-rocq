#!/usr/bin/env python3
"""Specialize the exact source presize calls and their check_a arena-entry seam."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import Encoder, read_program
ROOT = Path(__file__).resolve().parents[2]
SOURCE_SHA = '80d245634197fc34ed64228ed34f90619e3df50cd3133399542fff8a8a80c789'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source program changed')
    data, functions = read_program(source)
    expected = [('pow2_at_least', 'pow2Function'), ('app_presize', 'presizeFunction 5'),
                ('lam_presize', 'presizeFunction 28'), ('forall_presize', 'presizeFunction 30'),
                ('presize_tables', 'presizeTablesFunction 243')]
    indices = {name: next(i for i, f in enumerate(functions) if f[0] == name) for name, _ in expected}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({j//32 for j in indices.values()}))
    text = f'''(** Concrete equalities for all five actual presize functions, followed
    by the exact memory update and frame theorem. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLConsPresize AguaLPow2AtLeast
  AguaLPresizeTables AguaLPresizeFrame AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words AguaL AguaLConsPresize AguaLPow2AtLeast AguaLPresizeTables AguaLPresizeFrame.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
'''
    for name, term in expected:
        index = indices[name]
        text += f'''Theorem checker_{name}_definition : AguaCheckerSourceFn{index:04d}={term}.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_lookup : lookup AguaCheckerSourceProgram "{name}"=Some ({term}).
Proof. rewrite <-checker_{name}_definition; vm_compute; reflexivity. Qed.
'''
    text += '''Theorem checker_presize_stage fuel s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "presize_tables" [] s=Ok (values,t) ->
  values=[W 0] /\\ t=State (presizeTablesMem (heap s) 243 5 28 30) (locals s).
Proof.
  apply presize_tables_invoke_success; [exact checker_presize_tables_lookup|exact checker_pow2_at_least_lookup|
    exact checker_app_presize_lookup|exact checker_lam_presize_lookup|exact checker_forall_presize_lookup].
Qed.
Theorem checker_presize_frame fuel s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "presize_tables" [] s=Ok (values,t) ->
  HeaderFrame [tier0 5;tier0 28;tier0 30] (heap s) (heap t).
Proof.
  intro Run; destruct (checker_presize_stage fuel s values t Run) as [Values State]; rewrite State.
  apply presize_tables_header_frame.
Qed.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerPresizeStage.v').write_text(text)
    index = next(i for i, f in enumerate(functions) if f[0] == 'check_a')
    body = functions[index][3]
    for name in ['cap_check', 'pb_check', 'presize_tables']:
        if body[0] != 'seq' or body[1] != ['call', ['2'], name, []]:
            raise ValueError('actual check_a initial-call prefix changed')
        body = body[2]
    text = f'''(** Actual check_a reaches its arena interning tail from the exact
    presized loader heap and empty persistent cons tables. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLCapacity AguaLCapacityStage AguaLCapacityLoader
  AguaLAbiInitialHeap AguaLPresizeTables AguaLPresizeFrame AguaLPresizeEmpty AguaLPresizeLoaded
  AguaLPresizePrefix AguaLPresizeRun AguaCheckerTable AguaCheckerAbi AguaCheckerSourceData
  AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d} AguaCheckerCapacityStage AguaCheckerPinStage
  AguaCheckerPresizeStage.
Import ListNotations X64Words AguaL AguaLCapacity AguaLCapacityStage AguaLCapacityLoader AguaLAbiInitialHeap
  AguaLPresizeTables AguaLPresizeFrame AguaLPresizeEmpty AguaLPresizeLoaded AguaLPresizePrefix AguaLPresizeRun.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Definition checkerArenaTail : stmt := {Encoder('AguaCheckerSource', data).stmt(body)}.
Theorem checker_arena_entry_definition : AguaCheckerSourceFn{index:04d}=FunDecl 1 5 (presizedStageCalls checkerArenaTail).
Proof. vm_compute; reflexivity. Qed.
Theorem checker_arena_entry_lookup : lookup AguaCheckerSourceProgram "check_a"=
  Some (FunDecl 1 5 (presizedStageCalls checkerArenaTail)).
Proof. rewrite <-checker_arena_entry_definition; vm_compute; reflexivity. Qed.
Local Opaque checkerTable checkerArenaTail checkerPinROM checkerCapacitySlots.
Theorem checker_arena_entry input pins mode value fuel arguments values final :
  run AguaCheckerSourceProgram fuel "check_a" arguments
    (setGlobal (initialHeap checkerTable input pins) mode value)=Ok (values,final) ->
  CapacitiesN checkerCapacitySlots (setGlobal (initialHeap checkerTable input pins) mode value) /\\
  pins=checkerPinROM++skipn (List.length checkerPinROM) pins /\\
  exists k sig last next,
    fuel=Datatypes.S k /\\ values=retVal sig /\\ final=heap last /\\
    heap next=presizeTablesMem (setGlobal (initialHeap checkerTable input pins) mode value) 243 5 28 30 /\\
    HeaderFrame [tier0 5;tier0 28;tier0 30] (setGlobal (initialHeap checkerTable input pins) mode value) (heap next) /\\
    (forall a,In (CapacitySlot (tier0 a) true) checkerCapacitySlots -> EmptyConsMemory (heap next) a) /\\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) checkerArenaTail next=Ok (sig,last).
Proof.
  intro Run; destruct (@presized_stage_run AguaCheckerSourceProgram "check_a" 1 5 checkerArenaTail
    checkerCapacitySlots 244 checkerPinROM 243 5 28 30 fuel arguments
    (setGlobal (initialHeap checkerTable input pins) mode value) values final
    checker_arena_entry_lookup checker_capacity_lookup checker_pin_lookup
    checker_presize_tables_lookup checker_pow2_at_least_lookup checker_app_presize_lookup
    checker_lam_presize_lookup checker_forall_presize_lookup checker_capacity_tail_included checker_pin_rom_fit
    (mode_initial_capacity_fit checkerTable input pins checkerCapacitySlots mode value checker_abi_table_valid)
    Run) as [Bounds [Prefix [k [sig [last [next [Fuel [Values [Final [Heap [Frame Tail]]]]]]]]]]].
  split; [exact Bounds|split; [exact Prefix|]].
  exists k,sig,last,next; split; [exact Fuel|split; [exact Values|split; [exact Final|]]].
  split; [exact Heap|split; [exact Frame|split; [|exact Tail]]].
  intros a Member; rewrite Heap; apply loaded_capacity_presized_empty with (slots:=checkerCapacitySlots);
    assumption.
Qed.
'''
    (args.output/'AguaCheckerPresizePrefix.v').write_text(text)
    print('Generated five real presize function equations and complete check_a arena-entry invariant.')


if __name__ == '__main__':
    main()
