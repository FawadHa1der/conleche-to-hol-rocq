#!/usr/bin/env python3
"""Connect actual sequential ca_start acceptance to its first source-stage facts."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    text = '''(** Real machine acceptance implies the completed capacity and pinned-ROM
    checks inside the original check_a run.  Arena and logical checker
    correspondence remain separate obligations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL AguaLTable
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLAbiSequential AguaLCompilerOutcome AguaLTrampolineExit
  AguaLDriverSource AguaLDriverSuccess X64Artifact AguaCheckerTable AguaCheckerCompleteDriverExecution
  AguaCheckerDriverAcceptance AguaCheckerInitialStages AguaCheckerPinStage.
Import ListNotations X64Words X64 X64Parse X64Layout AguaLTable
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLAbiSequential AguaLCompilerOutcome AguaLTrampolineExit
  AguaLDriverSource AguaLDriverSuccess.
Open Scope list_scope.
Unset Implicit Arguments.
Definition CheckerDriverInitialFacts input pins := exists values memory,
  checkerDriverFirst input pins=AguaL.Ok (values,memory) /\\
  CheckerInitialStageFacts input pins memory.
Theorem checker_source_acceptance_initial input pins :
  CheckerDriverSourceAccepts input pins -> CheckerDriverInitialFacts input pins.
Proof.
  intros [values [memory [Run Accepted]]]; exists values,memory; split; [exact Run|].
  exact (checker_driver_first_initial input pins values memory Run).
Qed.
Theorem checker_source_acceptance_pin_prefix input pins :
  CheckerDriverSourceAccepts input pins ->
  pins=checkerPinROM++skipn (List.length checkerPinROM) pins.
Proof.
  intro Accept; destruct (checker_source_acceptance_initial input pins Accept)
    as [values [memory [Run [Capacity [Input [Pins Prefix]]]]]]; exact Prefix.
Qed.
Theorem checker_driver_initial_stages (h:Host (code checkerFile)) base size ip pp sp input pins target original :
  AbiCall base size ip pp sp input pins target original ->
  Eventually (hostExecutable h)
    (fun s=>ReturnedAt (DriverLayout (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
      (seqLayout checkerTable base 240 241 242 132) (checkerDriverFirst input pins)) sp original target
      (checkerDriverResult input pins) s /\\
      (regs (machine s) RDX=W 0 -> regs (machine s) RAX=checkerAccept ->
        CheckerDriverInitialFacts input pins /\\ pins=checkerPinROM++skipn (List.length checkerPinROM) pins))
    (State original (labels (hostExecutable h) "ca_start"%string)).
Proof.
  intro Call; eapply eventually_weaken;
    [|exact (checker_driver_source_acceptance h base size ip pp sp input pins target original Call)].
  intros s [Return Accept]; split; [exact Return|].
  intros Status Value; pose proof (Accept Status Value) as Source.
  split; [exact (checker_source_acceptance_initial input pins Source)|
    exact (checker_source_acceptance_pin_prefix input pins Source)].
Qed.
'''
    (args.output / 'AguaCheckerDriverInitialStages.v').write_text(text)
    print('Generated actual ca_start acceptance to capacity and full pinned-ROM prefix.')


if __name__ == '__main__':
    main()
