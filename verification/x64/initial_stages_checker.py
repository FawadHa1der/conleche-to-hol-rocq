#!/usr/bin/env python3
"""Compose the real check_a capacity/pin calls and the actual mode dispatcher."""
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
    index, function = next((i, f) for i, f in enumerate(functions) if f[0] == 'check_a')
    body = function[3]
    for name in ['cap_check', 'pb_check']:
        if body[0] != 'seq' or body[1] != ['call', ['2'], name, []]:
            raise ValueError('actual initial stage-call prefix changed')
        body = body[2]
    text = f'''(** The exact first two calls in the original check_a body
    establish capacities and the ROM prefix, which survive its full tail. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLModeDispatch AguaLStageCalls AguaLInitialStageRun
  AguaLCapacity AguaLCapacityStage AguaLCapacityLoader AguaLPinPrefix AguaLNoByteWrites
  AguaLAbiLayout AguaLAbiInitialHeap AguaCheckerTable AguaCheckerAbi AguaCheckerSourceData
  AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d} AguaCheckerModeCode AguaCheckerModeSource
  AguaCheckerCapacityStage AguaCheckerPinStage AguaCheckerByteFrame AguaCheckerCallExecution
  AguaCheckerCompleteDriverExecution.
Import ListNotations X64Words AguaL AguaLModeDispatch AguaLStageCalls AguaLInitialStageRun
  AguaLCapacity AguaLCapacityStage AguaLCapacityLoader AguaLPinPrefix AguaLNoByteWrites
  AguaLAbiLayout AguaLAbiInitialHeap.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Definition checkerPhaseARest : stmt := {Encoder('AguaCheckerSource', data).stmt(body)}.
Theorem checker_phase_a_definition : AguaCheckerSourceFn{index:04d}=
  FunDecl 1 5 (initialStageCalls checkerPhaseARest).
Proof. vm_compute; reflexivity. Qed.
Theorem checker_phase_a_lookup : lookup AguaCheckerSourceProgram "check_a"=
  Some (FunDecl 1 5 (initialStageCalls checkerPhaseARest)).
Proof. rewrite <-checker_phase_a_definition; vm_compute; reflexivity. Qed.
Definition CheckerInitialStageFacts input pins final :=
  CapacitiesN checkerCapacitySlots final /\\ bytes final 243=input /\\ bytes final 244=pins /\\
  pins=checkerPinROM++skipn (List.length checkerPinROM) pins.
Local Opaque checkerTable checkerPhaseARest checkerPinROM checkerCapacitySlots initialHeap abiFuel abiFuelM.
Theorem checker_phase_a_initial input pins mode value fuel arguments values final :
  run AguaCheckerSourceProgram fuel "check_a" arguments
    (setGlobal (initialHeap checkerTable input pins) mode value)=Ok (values,final) ->
  CheckerInitialStageFacts input pins final.
Proof.
  intro Run.
  destruct (@initial_stage_run AguaCheckerSourceProgram "check_a" 1 5 checkerPhaseARest
    checkerCapacitySlots 244 checkerPinROM fuel arguments
    (setGlobal (initialHeap checkerTable input pins) mode value) values final
    checker_phase_a_lookup checker_capacity_lookup checker_pin_lookup
    checker_capacity_tail_included checker_pin_rom_fit
    (mode_initial_capacity_fit checkerTable input pins checkerCapacitySlots mode value checker_abi_table_valid)
    checker_source_no_byte_writes Run) as [Bounds [Bytes Prefix]].
  unfold CheckerInitialStageFacts; split; [exact Bounds|split].
  - rewrite Bytes; apply initial_heap_bytes_input.
  - split; [rewrite Bytes; apply initial_heap_bytes_pins|exact Prefix].
Qed.
Theorem checker_mode3_initial input pins fuel values final :
  run AguaCheckerSourceProgram (Datatypes.S fuel) "check" []
    (setGlobal (initialHeap checkerTable input pins) 8 (W 3))=Ok (values,final) ->
  CheckerInitialStageFacts input pins final.
Proof.
  intro Run; rewrite checker_mode3_dispatch in Run.
  unfold mapResult,bind in Run.
  destruct (run AguaCheckerSourceProgram fuel "check_a" [W 0]
    (setGlobal (initialHeap checkerTable input pins) checkerMode (W 3))) as [[vs m]|err] eqn:PhaseA;
    [|discriminate].
  cbn [firstResult] in Run; inversion Run; subst values final.
  exact (@checker_phase_a_initial input pins checkerMode (W 3) fuel [W 0] vs m PhaseA).
Qed.
Theorem checker_driver_first_initial input pins values final :
  checkerDriverFirst input pins=Ok (values,final) -> CheckerInitialStageFacts input pins final.
Proof.
  unfold checkerDriverFirst; rewrite <-checker_source_fuel; apply checker_mode3_initial.
Qed.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerInitialStages.v').write_text(text)
    print('Generated actual check_a prefix and mode-three source input invariants.')


if __name__ == '__main__':
    main()
