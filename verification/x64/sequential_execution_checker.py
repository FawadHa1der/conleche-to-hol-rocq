#!/usr/bin/env python3
"""Specialize the actual sequential interval to the original L checker run."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    text = '''(** Actual ca_check_seq in checker.s, through its concrete
    compiler and inliner, to the original pre-inlining L check function.
    The two-call driver and staged checker semantic connection are separate. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL AguaLTable
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit AguaLAbiLayout AguaLAbiWordLimits
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialInput AguaLAbiSequentialExecute AguaLAbiSequentialProgram
  X64Artifact AguaCheckerTable AguaCheckerSourceProgram AguaCheckerSourceCompiler AguaCheckerAbi
  AguaCheckerCallExecution AguaCheckerSequentialCode AguaCheckerSequentialLink.
Import ListNotations X64Words X64 X64Parse X64Layout AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLTrampolineExit AguaLAbiLayout AguaLAbiWordLimits AguaLAbiSequential AguaLAbiSequentialCall
  AguaLAbiSequentialInput AguaLAbiSequentialExecute AguaLAbiSequentialProgram.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed abiFuelM abiFuel.
Theorem checker_sequential_execution (h:Host (code checkerFile)) base size input n pins np sp target original m :
  SeqCall checkerTable base size sp target original ->
  MemRel (abiLayout checkerTable base input n pins np) m (dmem original) ->
  Eventually (hostExecutable h)
    (ReturnedAt (seqLayout checkerTable base 240 241 242 132) sp original target
      (AguaL.run AguaCheckerSourceProgram abiFuel "check" []
        (seqMem m 8 9 11 240 241 242 132 (regs original RSI) (regs original RDX))))
    (State original (labels (hostExecutable h) "ca_check_seq")).
Proof.
  intros Call Memory; destruct (checkerSeq_segment base) as [site Code].
  destruct checker_sequential_globals as [Mode [Lo Hi]].
  assert (At:nth_error (code checkerFile) site=Some (Label "ca_check_seq")).
  { replace site with (site+0)%nat by apply Nat.add_0_r; apply Code; reflexivity. }
  rewrite (@labelAt (code checkerFile) h site "ca_check_seq" At).
  eapply seq_entry_execute; [exact checker_abi_table_valid|exact checker_sequential_parameters|exact Call|
    exact Mode|exact Lo|exact Hi|exact Memory|exact Code|reflexivity|].
  intros ready Entered.
  eapply eventually_weaken; [intros final Return; eapply seq_returned_caller; eassumption|].
  rewrite <-checker_source_fuel.
  eapply checker_artifact_source_correct.
  - reflexivity.
  - exact (seq_entered_layout _ _ _ _ _ _ _ _ _ _ _ _ _ Entered).
  - eapply seq_trampoline_input; [exact checker_abi_table_valid|exact checker_sequential_parameters|exact Call| | | |].
    + rewrite (seq_entered_table _ _ _ _ _ _ _ _ _ _ _ _ _ Entered); exact (seq_call_base _ _ _ _ _ _ Call).
    + apply (seq_entered_regs _ _ _ _ _ _ _ _ _ _ _ _ _ Entered); discriminate.
    + exact (seq_entered_descriptors _ _ _ _ _ _ _ _ _ _ _ _ _ Entered).
    + exact (seq_entered_caller _ _ _ _ _ _ _ _ _ _ _ _ _ Entered).
  - exact (seq_entered_memory _ _ _ _ _ _ _ _ _ _ _ _ _ Entered).
  - reflexivity.
  - cbn [seqLayout stackLow stackHigh]; pose proof abi_stack_value; lia.
  - rewrite (seq_entered_fuel _ _ _ _ _ _ _ _ _ _ _ _ _ Entered),abi_fuel_unsigned; reflexivity.
Qed.
(** The independent target audit reports all four assumption categories;
    avoid traversing the large concrete dependency graph twice here. *)
'''
    (args.output / 'AguaCheckerSequentialExecution.v').write_text(text)
    print('Generated exact sequential entry to original L checker execution obligation.')


if __name__ == '__main__':
    main()
