(** A single guard witness including the original loaded image
    and a readable slot for the output function call. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ELFMapping X64ELFCall X64ELFContent
  X64ExecutionBound X64NumericExecution AguaLPhysicalMemory AguaLCheckerImage
  AguaL AguaLNumericChecker AguaLCheckerABIResult AguaLDriverPhases AguaLDriverPhaseHeap
  AguaLBufferCall AguaLELFChecker AguaCheckerDriverAcceptance
  AguaLPendingPhaseB AguaLPendingDriver AguaLELFPending AguaLPendingChecks
  AguaLDriverErrorObservation AguaLAbortClass AguaLDriverAbortClass AguaLPendingFailure
  AguaLProcessStatus AguaLPendingFailedReads X64CallHoare X64ELFMainCall
  AguaLELFMainCall AguaLELFMainImage X64MainMoves AguaLELFCallerImage AguaLProtectedChecker
  X64MainTail AguaLELFTailImage AguaLProtectedPair AguaLPhysicalLayout
  AguaLTrampolineExit X64SetupStoreBytes X64Memory X64PrintGuard AguaLELFGuardImage AguaLELFWholeImage
  AguaLProtectedTriple X64OutputFrame.
Import X64Words X64 X64ELFMapping X64ELFCall X64ELFContent
  X64ExecutionBound X64NumericExecution AguaLPhysicalMemory AguaLCheckerImage
  AguaLNumericChecker AguaLCheckerABIResult AguaLBufferCall AguaLELFChecker
  AguaLDriverPhaseHeap AguaLPendingPhaseB AguaLPendingDriver AguaLELFPending
  AguaLPendingChecks AguaLDriverErrorObservation AguaLAbortClass AguaLDriverAbortClass AguaLPendingFailure.
Import X64CallHoare X64ELFMainCall AguaLELFMainCall AguaLELFMainImage X64MainMoves AguaLELFCallerImage AguaLProtectedChecker.
Import X64MainTail AguaLELFTailImage AguaLProtectedPair AguaLPhysicalLayout
  AguaLTrampolineExit X64SetupStoreBytes X64PrintGuard AguaLELFGuardImage AguaLELFWholeImage
  AguaLProtectedTriple X64OutputFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import X64PrintGuardMemory AguaLELFVerdict.
Import X64PrintGuardMemory AguaLELFVerdict.
From ConLeche Require Import X64Resident X64AbiOverlay AguaLProtectedImage.
Import X64Resident.
From ConLeche Require Import X64MainReturnFrame.
Import X64MainReturnFrame.
Module AguaLELFWholeGuard.
Local Opaque checkerText heapBase heapSize stackPointer.

(** The concrete argument setup reaches a nested sequence of register
    writes. The old helper used a match on the register index. Use the
    actual machine state directly, without function extensionality. *)
Definition GuardFrom image input pins before :=
  let initial := callState before (returnPC 4194304) in
  exists bound, forall bits, exists steps final rest after branch,
    (steps <= bound)%nat /\
    drive numericExecute (Datatypes.S steps) (State before (callPC 4194304)) bits =
      Some (final,rest) /\
    drive numericExecute (Datatypes.S steps + 10) (State before (callPC 4194304)) bits =
      Some (after,rest) /\
    drive numericExecute (Datatypes.S steps + 10 + 5) (State before (callPC 4194304)) bits =
      Some (branch,skip (skip rest)) /\
    (pc branch = W (1499863 + 4194304) <->
       regs (machine final) RDX <> W 1 /\ CompletedPending input pins) /\
    (pc branch <> W (1499863 + 4194304) -> pc branch = W (1499827 + 4194304)) /\
    regs (machine branch) RSP = address (stackPointer+376) /\
    pc after = printPC 4194304 /\
    regs (machine after) RSP = address (stackPointer+384) /\
    regs (machine after) RDI = regs (machine final) RAX /\
    regs (machine after) RSI = regs (machine final) RDX /\
    dmem (machine after) = dmem (machine final) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
      input pins initial (returnPC 4194304) final /\
    DriverOutcome initial (returnPC 4194304) input pins final /\
    Evidence heapBase inputBase (pinPointer 4194304) input pins (machine final) /\
    AguaLProcessStatus.Exact input pins (machine final) /\
    pc branch = destination 4194304 (regs (machine branch) RDI) (regs (machine branch) RSI) /\
    regs (machine branch) RDI = regs (machine final) RAX /\
    regs (machine branch) RSI = regs (machine final) RDX /\
    ImageAt image 4194304 (dmem (machine branch)) /\
    (exists v, load 8 (dmem (machine branch)) (callSP (machine branch)) = Some v) /\
    Resident 4194304 (dmem initial) (dmem (machine branch)) /\
    BranchFrame stackPointer (dmem initial) (machine branch) /\
    (forall t, t = 1 \/ t = 2 ->
      AguaLProcessStatus.exitCode (machine final) = t ->
      regs (machine final) RDX = W 2 /\
      checker_error_tag (regs (machine final) RAX) = W t /\
      (AguaLDriverPhases.phaseA input pins = AguaL.Error (AguaL.Aborted (regs (machine final) RAX)) \/
       AguaLPendingFailedReads.FailureTrace input pins (regs (machine final) RAX))).

Definition GuardExecution image value input pins save d :=
  GuardFrom image input pins
    (prior image 4194304 value heapBase heapSize inputBase stackPointer input
      (framed stackPointer save d)).

Theorem guard_from image value input pins save gap d before :
  Z.of_nat (List.length input) <= 64110976827376 ->
  (List.length save = 48)%nat ->
  Z.of_nat (List.length gap) = 731 ->
  MainFile image checkerText pins ->
  FileAt image 1494953 (entryWindow gap) ->
  AguaLELFMainCall.Ready 4194304 heapBase heapSize inputBase stackPointer
    input pins checkerText before ->
  dmem (callState before (returnPC 4194304)) =
    dmem (callState (prior image 4194304 value heapBase heapSize inputBase
      stackPointer input (framed stackPointer save d)) (returnPC 4194304)) ->
  GuardFrom image input pins before.
Proof.
  intros Space Saved Width Image Window [Step Text Apart Call] Memory.
  cbv beta delta [GuardFrom]. intro initial.
  fold initial in Text,Call,Memory.
  assert (Above : 2642696 + 4194304 <= Z.of_nat heapBase) by (rewrite heap_address; lia).
  assert (Top : Z.of_nat (stackPointer + 8) < wordModulus).
  { rewrite Nat2Z.inj_add, stack_address. unfold wordModulus. lia. }
  assert (StackTop : Z.of_nat (stackPointer + 384) < wordModulus).
  { rewrite Nat2Z.inj_add, stack_address. unfold wordModulus. lia. }
  assert (Room : (inputBase + List.length input + 24 <= stackPointer)%nat).
  { apply Nat2Z.inj_le. unfold inputBase.
    rewrite !Nat2Z.inj_add, heap_address, allocation_size, stack_address. lia. }
  destruct (loaded_guard image checkerText pins 4194304 value heapBase heapSize
    inputBase stackPointer input (framed stackPointer save d) gap Width Image Window
    ltac:(lia) Above (Nat.le_refl _) Room Top) as [Moves Separate].
  destruct (loaded_save image checkerText pins 4194304 value heapBase heapSize
    inputBase stackPointer input save d Image Saved ltac:(lia) Above
    (Nat.le_refl _) Room StackTop) as [SaveData SaveApart].
  rewrite <- Memory in Moves, SaveData.
  assert (InitialImage : ImageAt image 4194304 (dmem initial)).
  { rewrite Memory. exact (image_initial image checkerText 4194304 value heapBase heapSize inputBase stackPointer
      input (framed stackPointer save d) (AguaLELFMainCall.binary _ _ _ Image)
      ltac:(lia) ltac:(rewrite stack_address; lia) Top). }
  assert (High : Z.of_nat (stackPointer + 392) < wordModulus).
  { rewrite Nat2Z.inj_add, stack_address. unfold wordModulus. lia. }
  pose proof (higher_loaded stackPointer (dmem initial)) as RetWord.
  pose proof (extra_loaded 4194304 (dmem initial)) as Installed.
  assert (Disjoint : X64AbiOverlay.AbiImageApart (higher stackPointer (dmem initial))
      heapBase heapSize inputBase (List.length input)
      (pinPointer 4194304) (List.length pins) stackPointer).
  { apply higher_apart; [unfold inputBase in Room; lia|lia| |exact Top].
    apply Nat2Z.inj_le. rewrite Nat2Z.inj_add, pin_address,
      (pin_size _ _ _ Image), stack_address by lia. lia. }
  pose proof (protected_triple 4194304 heapBase heapSize inputBase
    (pinPointer 4194304) stackPointer input pins (returnPC 4194304) initial
    (1499049 + 4194304) (entryWindow gap) (Z.of_nat (stackPointer+336)) save
    (AguaLProtectedImage.overlay (extraImage 4194304 (dmem initial))
      (higher stackPointer (dmem initial)))
    ltac:(lia) ltac:(unfold wordModulus; lia)
    Text Apart ltac:(lia) ltac:(rewrite (window_size gap Width); unfold wordModulus; lia)
    Moves Separate ltac:(lia) ltac:(lia) SaveData SaveApart
    (AguaLProtectedImage.loaded _ _ _ Installed RetWord)
    (AguaLProtectedImage.apart _ _ _ _ _ _ _ _ _
      (extra_apart 4194304 (dmem initial) heapBase heapSize inputBase (List.length input)
      (List.length pins) stackPointer ltac:(lia) Above (pin_size _ _ _ Image)
      (Nat.le_refl _) Room Top) Disjoint) Call) as Term.
  destruct (terminates_execution _ _ _ Term) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as (steps & final & rest & Limit & Exec & Return & Retained & SaveBytes & Both).
  destruct (AguaLProtectedImage.split_loaded _ _ _ _ Installed RetWord Both)
    as [Preserved Higher].
  pose proof (retain image 4194304 _ _ ltac:(lia) ltac:(unfold wordModulus; lia)
    InitialImage Preserved) as FinalImage.
  pose proof (resident_retained 4194304 (dmem initial) _ ltac:(lia)
    ltac:(unfold wordModulus; lia) Preserved) as Kept.
  pose proof (drive_call 4194304 before bits steps final rest (Step bits) Exec) as First.
  pose proof (driver_outcome _ _ _ _ _ _ _ _ _ _ _ Call Return) as Outcome.
  pose proof (@returned_stack _ _ _ _ _ (proj2 (proj1 (proj2 (proj1 Return))))) as Stack.
  assert (Ret : final = State (machine final) (returnPC 4194304)).
  { rewrite <- (proj1 Outcome). destruct final. reflexivity. }
  assert (Read : Saves (dmem (machine final)) stackPointer).
  { intros k Range.
    destruct (nth_error save (k-(stackPointer+336))) as [b|] eqn:Cell.
    - exists b. specialize (SaveBytes _ b Cell).
      change (dmem (machine final) (X64Memory.offset (address (stackPointer+336))
        (k-(stackPointer+336))) = Some b) in SaveBytes.
      rewrite address_offset in SaveBytes.
      replace (stackPointer+336+(k-(stackPointer+336)))%nat with k in SaveBytes by lia.
      exact SaveBytes.
    - apply nth_error_None in Cell. lia. }
  destruct (split_window 4194304 _ gap Width Retained) as [PostCall Guard].
  destruct (tail_run 4194304 stackPointer (machine final) rest PostCall Stack Read)
    as (next & RunTail & Frame & SP & RDIWord & RSIWord).
  assert (Through : drive numericExecute (Datatypes.S steps + 10)
    (State before (callPC 4194304)) bits = Some (State next (printPC 4194304),rest)).
  { rewrite Ret in First. exact (drive_more _ _ _ _ _ _ _ _ _ First RunTail). }
  rewrite <- Frame in Read, Guard, FinalImage, Kept, Higher.
  destruct (print_guard_memory 4194304 stackPointer next rest ltac:(lia)
    ltac:(rewrite stack_address; lia) StackTop SP Read Guard)
    as (out & Gate & Arg1 & Arg2 & NewSP & Mem).
  destruct (branch_frame image 4194304 stackPointer next out ltac:(lia)
    ltac:(rewrite stack_address; lia) StackTop SP Read FinalImage Mem NewSP)
    as [BranchImage Ready].
  exists steps, final, rest, (State next (printPC 4194304)),
    (State out (destination 4194304 (regs next RDI) (regs next RSI))).
  split; [exact Limit|]. split; [exact First|]. split; [exact Through|].
  split; [exact (drive_more _ _ _ _ _ _ _ _ _ Through Gate)|].
  split.
  { cbn [pc]. rewrite selects_accept, RDIWord, RSIWord.
    exact (register_accept _ _ _ _ _ _ _ _ _ _ _ Return). }
  split.
  { cbn [pc]. unfold destination. destruct (accepted (regs next RDI) (regs next RSI)).
    - intro Different. exact (False_rect _ (Different eq_refl)).
    - intros. reflexivity. }
  split; [exact NewSP|].
  split; [reflexivity|]. split; [exact SP|]. split; [exact RDIWord|].
  split; [exact RSIWord|]. split; [exact Frame|]. split; [exact Return|]. split.
    + exact (driver_outcome _ _ _ _ _ _ _ _ _ _ _ Call Return).
    + pose proof (AguaLDriverPhases.phase_observation _ _ _ _ _ _ _ _ _ _ _ Return) as Phase.
      pose proof (checker_reply _ _ _ _ _ _ _ _ _ _ _ Return) as Heap.
      pose proof (verdict _ _ _ _ _ _ _ _ _ _ _ Return) as Result.
      split; [exact (explain _ _ _ _ _ _ Phase Result)|].
      pose proof (AguaLProcessStatus.exact_status _ _ _ _ _ _ Phase Heap Result) as Exit.
      split; [exact Exit|].
      split.
      { cbn [pc machine]. now rewrite Arg1, Arg2. }
      split; [exact (eq_trans Arg1 RDIWord)|]. split; [exact (eq_trans Arg2 RSIWord)|].
      split; [exact BranchImage|]. split; [exact Ready|].
      split; [exact (resident_push 4194304 stackPointer (dmem initial) next out
        ltac:(lia) ltac:(rewrite stack_address; lia) StackTop SP Kept Mem)|].
      split; [exact (pushed_frame stackPointer (dmem initial) next out
        High SP Higher Mem NewSP)|].
      intro t.
      exact (AguaLPendingFailedReads.process_origin _ _ _ t Phase Exit).
Qed.

(** Supply the original file to the ELF loader. The only byte conditions
    are the checker slices and caller instructions. The pin buffer and
    entire gap come from this same file at their linked file offsets. *)
Theorem whole_guard_status image value input save d :
  GuardFile image checkerText ->
  Z.of_nat (List.length input) <= 64110976827376 ->
  (List.length save = 48)%nat ->
  GuardExecution image value input (filePins image) save d.
Proof.
  intros FileOK Space Saved.
  destruct (whole_slices image checkerText FileOK checker_extent) as [Image Window].
  refine (guard_from image value input (filePins image) save (fileGap image) d _
    Space Saved (file_gap_size image) Image Window _ eq_refl).
  apply (AguaLELFMainCall.prepare image checkerText (filePins image) 4194304 value
    heapBase heapSize inputBase stackPointer input (framed stackPointer save d) Image).
  - lia.
  - rewrite heap_address. lia.
  - exact (Nat.le_refl _).
  - apply Nat2Z.inj_le. unfold inputBase.
    rewrite !Nat2Z.inj_add, heap_address, allocation_size, stack_address. lia.
  - rewrite Nat2Z.inj_add, stack_address. unfold wordModulus. lia.
Qed.

End AguaLELFWholeGuard.
Print Assumptions AguaLELFWholeGuard.whole_guard_status.
