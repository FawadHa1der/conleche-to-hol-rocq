(** Specialization to the parsed PT_LOAD ranges, exact checker text and
    RELA destinations of the validated ELF. The external call is at
    ca_start, not the process entry. This theorem models mapping an image
    before that call. It does not execute the dynamic linker or C harness. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ELFMapping X64ELFCall X64ELFContent
  X64ExecutionBound X64NumericExecution AguaLAbiCall AguaLCheckerImage
  AguaLNumericChecker AguaLCheckerABIResult.
Import X64Words X64 X64ELFMapping X64ELFCall X64ELFContent X64ExecutionBound
  X64NumericExecution AguaLAbiCall AguaLCheckerImage AguaLNumericChecker AguaLCheckerABIResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFChecker.

Theorem elf_checker_execution f bias value base size ip pp sp input pins target d :
  CheckerFile f checkerText ->
  0 <= bias -> 2642696 + bias < wordModulus ->
  separated bias base size ip (List.length input) pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target d ->
  let initial := mapped f bias value d in
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State initial (W (1675062 + bias))) bits = Some (final,rest) /\
    CheckerReturn bias base size ip pp sp input pins initial target final.
Proof.
  intros FileOK Low High Apart Call.
  destruct (installed_call f checkerText bias value base size ip pp sp input pins target d
    FileOK checker_extent Low High Apart Call) as [Code [Separate LoadedCall]].
  assert (Fits : 2633170 + bias < wordModulus) by lia.
  exact (checker_finite_execution bias base size ip pp sp input pins target
    (mapped f bias value d) Low Fits Code Separate LoadedCall).
Qed.

(** Discharge the file premises for the pinned slices, leaving the
    remaining bytes (such as unrelated harness code) arbitrary. *)
Corollary checker_slices_execution other bias value base size ip pp sp input pins target d :
  0 <= bias -> 2642696 + bias < wordModulus ->
  separated bias base size ip (List.length input) pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target d ->
  let initial := mapped (checkerFileBytes other checkerText) bias value d in
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State initial (W (1675062 + bias))) bits = Some (final,rest) /\
    CheckerReturn bias base size ip pp sp input pins initial target final.
Proof.
  exact (elf_checker_execution _ _ _ _ _ _ _ _ _ _ _ _
    (checker_slices other checkerText checker_extent)).
Qed.

Theorem elf_driver_outcome f bias value base size ip pp sp input pins target d :
  CheckerFile f checkerText ->
  0 <= bias -> 2642696 + bias < wordModulus ->
  separated bias base size ip (List.length input) pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target d ->
  let initial := mapped f bias value d in
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State initial (W (1675062 + bias))) bits = Some (final,rest) /\
    CheckerReturn bias base size ip pp sp input pins initial target final /\
    DriverOutcome initial target input pins final.
Proof.
  intros FileOK Low High Apart Call.
  destruct (installed_call f checkerText bias value base size ip pp sp input pins target d
    FileOK checker_extent Low High Apart Call) as [_ [_ LoadedCall]].
  destruct (elf_checker_execution f bias value base size ip pp sp input pins target d
    FileOK Low High Apart Call) as [bound Run].
  exists bound. intro bits. destruct (Run bits) as (steps & final & rest & Limit & Exec & Return).
  exists steps,final,rest. split; [exact Limit|]. split; [exact Exec|]. split; [exact Return|].
  exact (driver_outcome bias base size ip pp sp input pins _ target final LoadedCall Return).
Qed.

End AguaLELFChecker.
Print Assumptions AguaLELFChecker.elf_driver_outcome.
Print Assumptions AguaLELFChecker.checker_slices_execution.
Print Assumptions AguaLELFChecker.elf_checker_execution.
