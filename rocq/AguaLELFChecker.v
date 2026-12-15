(** Specialization to the parsed PT_LOAD ranges, exact checker text and
    RELA destinations of the validated ELF. The external call is at
    ca_start, not the process entry. This theorem models mapping an image
    before that call. It does not execute the dynamic linker or C harness. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ELFMapping X64ELFCall X64ELFContent
  X64ExecutionBound X64NumericExecution AguaLAbiCall AguaLCheckerImage
  AguaLNumericChecker AguaLCheckerABIResult AguaLDriverPhases AguaLDriverPhaseHeap
  AguaLBufferCall X64CheckerSetup AguaLAbiLayout AguaCheckerTable.
Import X64Words X64 X64ELFMapping X64ELFCall X64ELFContent X64ExecutionBound
  X64NumericExecution AguaLAbiCall AguaLCheckerImage AguaLNumericChecker AguaLCheckerABIResult AguaLBufferCall.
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

(** One witness layout. Place the image at load bias 4 MiB and the
    checker allocation at 4 GiB. The buffers follow it consecutively.
    The mapped 32-byte caller window begins at 64 TiB. This constructs
    a machine call for arbitrary bytes in that space, including empty
    buffers. None of these addresses is an assertion about host ASLR. *)
Definition heapBase := Z.to_nat 4294967296.
Definition heapSize := AguaLAbiLayout.drvNeed checkerTable.
Definition inputBase := (heapBase + heapSize)%nat.
Definition pinBase (input : list byte) := (inputBase + List.length input)%nat.
Definition stackPointer := Z.to_nat 70368744177688.

Lemma heap_address : Z.of_nat heapBase = 4294967296.
Proof. unfold heapBase. rewrite Z2Nat.id by lia. reflexivity. Qed.
Lemma allocation_size : Z.of_nat heapSize = 6253472382992.
Proof. exact X64CheckerSetup.checker_entry_size. Qed.
Lemma stack_address : Z.of_nat stackPointer = 70368744177688.
Proof. unfold stackPointer. rewrite Z2Nat.id by lia. reflexivity. Qed.
Local Opaque heapBase heapSize stackPointer checkerText.

Definition prepared input pins target d :=
  callData heapBase heapSize inputBase (pinBase input) stackPointer input pins target d.

Theorem bytes_driver_outcome other value input pins target d :
  Z.of_nat (List.length input) + Z.of_nat (List.length pins) <= 64110976827376 ->
  let initial := mapped (checkerFileBytes other checkerText) 4194304 value
    (prepared input pins target d) in
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State initial (W (1675062 + 4194304))) bits = Some (final,rest) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinBase input) stackPointer
      input pins initial target final /\
    DriverOutcome initial target input pins final.
Proof.
  intro Space.
  assert (Image : 2642696 + 4194304 <= Z.of_nat heapBase) by (rewrite heap_address; lia).
  assert (Top : Z.of_nat (stackPointer + 8) < wordModulus).
  { rewrite Nat2Z.inj_add, stack_address. unfold wordModulus. lia. }
  assert (Room : (pinBase input + List.length pins + 24 <= stackPointer)%nat).
  { apply Nat2Z.inj_le. unfold pinBase, inputBase.
    rewrite !Nat2Z.inj_add, heap_address, allocation_size, stack_address. lia. }
  destruct (buffer_call 4194304 heapBase heapSize inputBase (pinBase input)
    stackPointer input pins target d Image (Nat.le_refl _) (Nat.le_refl _) Room Top)
    as [Apart Call].
  exact (elf_driver_outcome _ 4194304 value _ _ _ _ _ _ _ _ _
    (checker_slices other checkerText checker_extent) ltac:(lia)
    ltac:(unfold wordModulus; lia) Apart Call).
Qed.

(** Use the same execution witness for the two original L calls,
    including the first call's high-bit dispatch and heap handoff. *)
Theorem bytes_phase_outcomes other value input pins target d :
  Z.of_nat (List.length input) + Z.of_nat (List.length pins) <= 64110976827376 ->
  let initial := mapped (checkerFileBytes other checkerText) 4194304 value
    (prepared input pins target d) in
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State initial (W (1675062 + 4194304))) bits = Some (final,rest) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinBase input) stackPointer
      input pins initial target final /\
    DriverOutcome initial target input pins final /\
    AguaLDriverPhases.PhaseObservation input pins (machine final).
Proof.
  intro Space.
  destruct (bytes_driver_outcome other value input pins target d Space) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as (steps & final & rest & Limit & Exec & Return & Outcome).
  exists steps,final,rest. split; [exact Limit|]. split; [exact Exec|].
  split; [exact Return|]. split; [exact Outcome|].
  exact (AguaLDriverPhases.phase_observation _ _ _ _ _ _ _ _ _ _ _ Return).
Qed.

(** On status zero the heap of the final L phase is represented in
    physical memory at return. The other cases retain the resource
    exit and the original non-fuel error with its exact code. *)
Theorem bytes_phase_heap other value input pins target d :
  Z.of_nat (List.length input) + Z.of_nat (List.length pins) <= 64110976827376 ->
  let initial := mapped (checkerFileBytes other checkerText) 4194304 value
    (prepared input pins target d) in
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State initial (W (1675062 + 4194304))) bits = Some (final,rest) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinBase input) stackPointer
      input pins initial target final /\
    DriverOutcome initial target input pins final /\
    AguaLDriverPhases.PhaseObservation input pins (machine final) /\
    AguaLDriverPhaseHeap.Reply heapBase inputBase (pinBase input) input pins (machine final).
Proof.
  intro Space.
  destruct (bytes_phase_outcomes other value input pins target d Space) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as (steps & final & rest & Limit & Exec & Return & Outcome & Phase).
  exists steps,final,rest. split; [exact Limit|]. split; [exact Exec|].
  split; [exact Return|]. split; [exact Outcome|]. split; [exact Phase|].
  exact (AguaLDriverPhaseHeap.checker_reply _ _ _ _ _ _ _ _ _ _ _ Return).
Qed.

End AguaLELFChecker.
Print Assumptions AguaLELFChecker.bytes_phase_heap.
Print Assumptions AguaLELFChecker.bytes_phase_outcomes.
Print Assumptions AguaLELFChecker.bytes_driver_outcome.
Print Assumptions AguaLELFChecker.elf_driver_outcome.
Print Assumptions AguaLELFChecker.checker_slices_execution.
Print Assumptions AguaLELFChecker.elf_checker_execution.
