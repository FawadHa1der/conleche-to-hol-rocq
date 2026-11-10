#!/usr/bin/env python3
"""Specialize the external ABI call bridge to the actual pinned checker."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    text = '''(** Physical external call to the original, pre-inlining L checker.
    The exact setup/trampoline/function instruction intervals are proved in
    checker.s. Driver phase sequencing and checker staging remain separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit AguaLAbiLayout AguaLAbiSetup
  AguaLAbiWordLimits AguaLAbiInitialHeap AguaLAbiCall AguaLAbiTrampolineInput AguaLAbiReturned AguaLAbiProgram
  X64Artifact AguaCheckerTable AguaCheckerSourceProgram AguaCheckerSourceCompiler AguaCheckerAbi AguaCheckerAbiExecution.
Import ListNotations X64Words X64 X64Parse X64Layout AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit
  AguaLAbiLayout AguaLAbiSetup AguaLAbiWordLimits AguaLAbiInitialHeap AguaLAbiCall AguaLAbiTrampolineInput AguaLAbiReturned AguaLAbiProgram.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed abiFuelM abiFuel.
Lemma checker_source_fuel : Datatypes.S abiFuelM=abiFuel.
Proof. pose proof abi_fuel_allowance; change (abiFuelM+1=abiFuel)%nat in H; lia. Qed.
Theorem checker_call_execution (h:Host (code checkerFile)) base size inputPointer pinPointer sp input pins target original :
  AbiCall base size inputPointer pinPointer sp input pins target original -> (abiNeed checkerTable<=size)%nat ->
  (Z.of_nat (List.length input)<halfModulus)%Z -> (Z.of_nat (List.length pins)<halfModulus)%Z ->
  Eventually (hostExecutable h)
    (ReturnedAt (abiLayout checkerTable base inputPointer (List.length input) pinPointer (List.length pins)) sp original target
      (AguaL.run AguaCheckerSourceProgram abiFuel "check" [] (initialHeap checkerTable input pins)))
    (State original (labels (hostExecutable h) "ca_setup")).
Proof.
  intros Call Need InputBound PinBound.
  eapply checker_setup_execution.
  - eapply abi_call_fits; try eassumption; exact checker_abi_table_valid.
  - eapply abi_call_geometry; eassumption.
  - exact (call_registers Call).
  - exact (call_zero Call).
  - exact (call_input Call).
  - exact (call_pins Call).
  - intros ready Entered.
    destruct (@setup_entered_fields checkerTable base inputPointer pinPointer input pins original ready (call_registers Call) Entered)
      as [Table [Fuel [Registers [Vectors [Layout [Memory [Descriptors Bytes]]]]]]].
    eapply eventually_weaken; [intros final Return; eapply returned_setup_caller; eassumption|].
    rewrite <-checker_source_fuel.
    eapply checker_artifact_source_correct; [reflexivity|exact Layout| |exact Memory|reflexivity|apply abi_stack_room|].
    + eapply abi_trampoline_input; try eassumption; exact checker_abi_table_valid.
    + rewrite Fuel,abi_fuel_unsigned; reflexivity.
Qed.
Print Assumptions checker_call_execution.
'''
    (args.output / 'AguaCheckerCallExecution.v').write_text(text)
    print('Generated actual external-call to pre-inlining checker execution obligation.')


if __name__ == '__main__':
    main()
