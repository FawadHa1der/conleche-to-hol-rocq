#!/usr/bin/env python3
"""Specialize the mode-aware physical call bridge to both real stage-A entries."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    text = '''(** Actual stage-A machine entry to the original pre-inlining L
    program, with global8 selected by its real store. Staged checker semantic
    refinement and the sequential driver's second call remain separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL AguaLTable
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit AguaLAbiLayout AguaLAbiWordLimits
  AguaLAbiDescriptorValues AguaLAbiMemoryFrame AguaLAbiInitialHeap AguaLAbiCall AguaLAbiProgram
  AguaLAbiGlobalCell AguaLAbiModeCode AguaLAbiModeEntry AguaLAbiModeSetup AguaLAbiModeMemory
  AguaLAbiModeTrampoline AguaLAbiModeReturned
  X64Artifact AguaCheckerTable AguaCheckerSourceProgram AguaCheckerSourceCompiler
  AguaCheckerAbi AguaCheckerAbiLink AguaCheckerModeCode AguaCheckerModeLink AguaCheckerModeSource AguaLModeDispatch.
Import ListNotations X64Words X64 X64Parse X64Layout AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit
  AguaLAbiLayout AguaLAbiWordLimits AguaLAbiDescriptorValues AguaLAbiMemoryFrame AguaLAbiInitialHeap AguaLAbiCall AguaLAbiProgram
  AguaLAbiGlobalCell AguaLAbiModeCode AguaLAbiModeEntry AguaLAbiModeSetup AguaLAbiModeMemory AguaLAbiModeTrampoline AguaLAbiModeReturned AguaLModeDispatch.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed abiFuelM abiFuel.
Lemma checker_mode_source_fuel : Datatypes.S abiFuelM=abiFuel.
Proof. pose proof abi_fuel_allowance; change (abiFuelM+1=abiFuel)%nat in H; lia. Qed.
Theorem checker_mode_call_execution (h:Host (code checkerFile)) label value site
    base size inputPointer pinPointer sp input pins target original :
  Segment (code checkerFile) site (modeCode label (W (Z.of_nat (abiNeed checkerTable)))
    (abiGlobalOffset checkerTable checkerMode) value) ->
  AbiCall base size inputPointer pinPointer sp input pins target original -> (abiNeed checkerTable<=size)%nat ->
  (Z.of_nat (List.length input)<halfModulus)%Z -> (Z.of_nat (List.length pins)<halfModulus)%Z ->
  Eventually (hostExecutable h)
    (ReturnedAt (abiLayout checkerTable base inputPointer (List.length input) pinPointer (List.length pins)) sp original target
      (AguaL.run AguaCheckerSourceProgram abiFuel "check" []
        (AguaL.setGlobal (initialHeap checkerTable input pins) checkerMode value)))
    (State original (labels (hostExecutable h) label)).
Proof.
  intros EntryCode Call Need InputBound PinBound.
  pose proof (abi_call_geometry checkerTable _ _ _ _ _ _ _ _ _ Call Need) as Geometry.
  destruct checker_setup_segment as [setupSite SetupCode].
  eapply mode_setup_at_label; [exact EntryCode|exact SetupCode| | | |].
  - eapply abi_call_fits; try eassumption; exact checker_abi_table_valid.
  - eapply setup_owned_from_zero; [exact checker_abi_table_valid|exact Geometry|
      exact (setup_register_base _ _ _ _ _ _ (call_registers Call))|exact (call_zero Call)].
  - eapply abi_global_owned; [exact checker_abi_table_valid|exact Geometry|
      exact (setup_register_base _ _ _ _ _ _ (call_registers Call))|exact (call_zero Call)|exact checker_mode_in_range].
  - intros ready Ready; eapply eventually_weaken; [intros final Return; eapply returned_mode_caller; eassumption|].
    rewrite <-checker_mode_source_fuel.
    eapply checker_artifact_source_correct; [reflexivity|eapply checker_abi_layout_valid; exact Geometry| | |reflexivity|apply abi_stack_room|].
    + eapply mode_trampoline_input; try eassumption; [exact checker_abi_table_valid|exact checker_mode_in_range].
    + eapply mode_setup_represents; try eassumption; [exact checker_abi_table_valid|exact checker_abi_io_valid|exact checker_mode_in_range].
    + rewrite (mode_setup_fuel _ _ _ _ _ Ready),abi_fuel_unsigned; reflexivity.
Qed.
'''
    for name, label, value, segment in (
            ('checker_start_a_execution', 'ca_start_a', 1, 'checkerStartA_segment'),
            ('checker_start_a0_execution', 'ca_start_a0', 3, 'checkerStartA0_segment')):
        text += f'''Theorem {name} (h:Host (code checkerFile)) base size inputPointer pinPointer sp input pins target original :
  AbiCall base size inputPointer pinPointer sp input pins target original -> (abiNeed checkerTable<=size)%nat ->
  (Z.of_nat (List.length input)<halfModulus)%Z -> (Z.of_nat (List.length pins)<halfModulus)%Z ->
  Eventually (hostExecutable h)
    (ReturnedAt (abiLayout checkerTable base inputPointer (List.length input) pinPointer (List.length pins)) sp original target
      (AguaL.run AguaCheckerSourceProgram abiFuel "check" []
        (AguaL.setGlobal (initialHeap checkerTable input pins) checkerMode (W {value}))))
    (State original (labels (hostExecutable h) "{label}")).
Proof. intros Call Need InputBound PinBound; destruct {segment} as [site Code].
  eapply checker_mode_call_execution; eassumption.
Qed.
Print Assumptions {name}.
'''
    text += '''Theorem checker_start_a0_first_phase (h:Host (code checkerFile)) base size inputPointer pinPointer sp input pins target original :
  AbiCall base size inputPointer pinPointer sp input pins target original -> (abiNeed checkerTable<=size)%nat ->
  (Z.of_nat (List.length input)<halfModulus)%Z -> (Z.of_nat (List.length pins)<halfModulus)%Z ->
  Eventually (hostExecutable h)
    (ReturnedAt (abiLayout checkerTable base inputPointer (List.length input) pinPointer (List.length pins)) sp original target
      (AguaL.mapResult firstResult (AguaL.run AguaCheckerSourceProgram abiFuelM "check_a" [W 0]
        (AguaL.setGlobal (initialHeap checkerTable input pins) checkerMode (W 3)))))
    (State original (labels (hostExecutable h) "ca_start_a0")).
Proof. intros Call Need InputBound PinBound.
  rewrite <-checker_mode3_dispatch,checker_mode_source_fuel.
  eapply checker_start_a0_execution; eassumption.
Qed.
Print Assumptions checker_start_a0_first_phase.
'''
    (args.output / 'AguaCheckerModeExecution.v').write_text(text)
    print('Generated both real stage-A mode-aware external execution obligations.')


if __name__ == '__main__':
    main()
