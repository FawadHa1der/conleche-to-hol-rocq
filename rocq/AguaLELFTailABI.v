(** A System V tail call from the actual saved-word layout. The start
    is the job-count load. The stop is the first instruction of
    print_verdict, before its PUSH. The caller's six nonvolatile
    registers, aligned stack, and return word are all observed there. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ELFMapping X64ELFMainCall
  X64MainMoves X64MainTail X64SetupStoreBytes X64CallHoare
  X64NumericExecution X64ExecutionBound X64OutputExecution X64CallerExecution
  X64PLTExecution X64MainReturnFrame X64MainCalleeSaves
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit AguaLNumericChecker
  AguaLProtectedTriple AguaLCheckerImage AguaLPendingDriver
  AguaLELFMainCall AguaLELFMainImage AguaLELFTailImage AguaLELFWholeImage
  AguaLELFCallerStack AguaLELFCallerReady AguaLELFChecker
  AguaLELFPrintRequest AguaLELFRequestImage AguaLELFCallerWord AguaLELFMainReturn
  X64PrintGuard AguaLPendingOriginDriver AguaLPendingChecks AguaLPendingPhaseB
  AguaLDriverPhaseHeap AguaLELFPending.
Import X64Words X64 X64ELFMapping X64ELFMainCall X64MainMoves X64MainTail
  X64SetupStoreBytes X64CallHoare X64NumericExecution X64ExecutionBound
  X64OutputExecution X64CallerExecution X64PLTExecution X64MainReturnFrame X64MainCalleeSaves
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit AguaLNumericChecker
  AguaLProtectedTriple AguaLCheckerImage AguaLPendingDriver
  AguaLELFMainCall AguaLELFMainImage AguaLELFTailImage AguaLELFWholeImage
  AguaLELFCallerStack AguaLELFCallerReady AguaLELFChecker
  AguaLELFPrintRequest AguaLELFRequestImage AguaLELFCallerWord AguaLELFMainReturn
  X64PrintGuard.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFTailABI.

Local Opaque heapBase heapSize stackPointer checkerText filePins linked
  caller mainEntry numericExecute pltExecute W U.

(** The same accepting pair handed to print_verdict witnesses the
    handoff heap, actual pending positions and checks, and the physical
    memory relation for the final phase B heap. *)
Definition AcceptedQueue input pins final next :=
  regs (machine final) RDX <> W 1 /\
  exists m count last,
    Handoff input pins m count /\
    AguaLPendingOriginDriver.Positions m count /\
    AguaLPendingPhaseB.PendingRun m count last /\
    AguaLPendingChecks.Checks m count last /\
    MemRel (AguaLDriverPhaseHeap.returnLayout heapBase inputBase
      (pinPointer 4194304) input pins) last (dmem next).

Lemma queue_iff input pins initial final next :
  CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
    input pins initial (returnPC 4194304) final ->
  regs next RDI = regs (machine final) RAX ->
  regs next RSI = regs (machine final) RDX ->
  dmem next = dmem (machine final) ->
  ((regs next RSI = W 0 /\ regs next RDI = acceptWord) <->
    AcceptedQueue input pins final next).
Proof.
  intros Return Arg Status Memory. rewrite Status, Arg.
  pose proof (AguaLELFPending.verdict _ _ _ _ _ _ _ _ _ _ _ Return) as Report.
  split.
  - intros [OK Value].
    destruct (AguaLPendingChecks.machine_checks _ _ _ _ _ _ Report OK Value)
      as (m & count & last & Hand & Run & Checks & Rel).
    split; [exact (proj1 (proj1 (proj1 Report) (conj OK Value)))|].
    exists m,count,last. rewrite Memory.
    exact (conj Hand (conj (AguaLPendingOriginDriver.positions _ _ _ _ Hand)
      (conj Run (conj Checks Rel)))).
  - intros [Live (m & count & last & Hand & _ & Run & _)].
    apply (proj2 (proj1 Report)). split; [exact Live|].
    exists m,count,last. exact (conj Hand Run).
Qed.

Definition PrintEntry input pins rs target final next :=
  Nonvolatile rs next /\
  regs next RSP = address (stackPointer+384) /\
  U (regs next RSP) mod 16 = 8 /\
  load 8 (dmem next) (regs next RSP) = Some (U target) /\
  regs next RDI = regs (machine final) RAX /\
  regs next RSI = regs (machine final) RDX /\
  dmem next = dmem (machine final) /\
  ((regs next RSI = W 0 /\ regs next RDI = acceptWord) <->
    regs (machine final) RDX <> W 1 /\ CompletedPending input pins) /\
  ((regs next RSI = W 0 /\ regs next RDI = acceptWord) <->
    AcceptedQueue input pins final next).

Lemma alignment : U (address (stackPointer+384)) mod 16 = 8.
Proof.
  rewrite address_value.
  - rewrite Nat2Z.inj_add, stack_address. reflexivity.
  - rewrite Nat2Z.inj_add, stack_address. unfold wordModulus. lia.
Qed.

Definition TailRun f value input mode rs d target :=
  let first := entry f value input mode rs d target in
  let initial := atChecker f value input mode rs d target in
  exists bound, forall bits, exists steps final rest next,
    (steps <= bound)%nat /\
    drive pltExecute 10 first bits = Some (State initial (startPC 4194304),bits) /\
    drive pltExecute (9+Datatypes.S steps) first bits = Some (final,rest) /\
    drive pltExecute (9+(Datatypes.S steps+10)) first bits =
      Some (State next (printPC 4194304),rest) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
      input (filePins f) initial (returnPC 4194304) final /\
    PrintEntry input (filePins f) rs target final next.

Theorem sequential_tail f value input mode rs d target :
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  TailRun f value input mode rs d target.
Proof.
  intros Space Few.
  set (image := linked (octet f)).
  set (old := place stackPointer target d).
  set (before := mainEntry image 4194304 value heapBase heapSize inputBase
    stackPointer input mode rs old).
  set (initial := callState before (returnPC 4194304)).
  destruct (proj1 (linked_image (octet f))) as (Guard & Select & Serial & _).
  fold image in Guard, Select, Serial.
  destruct (whole_slices image checkerText Guard checker_extent) as [FileOK _].
  assert (Above : 2642696 + 4194304 <= Z.of_nat heapBase) by (rewrite heap_address; lia).
  assert (High : Z.of_nat (stackPointer + 392) < wordModulus).
  { rewrite Nat2Z.inj_add, stack_address. unfold wordModulus. lia. }
  assert (Room : (inputBase + List.length input + 24 <= stackPointer)%nat).
  { apply Nat2Z.inj_le. unfold inputBase.
    rewrite !Nat2Z.inj_add, heap_address, allocation_size, stack_address. lia. }
  destruct (caller_ready image checkerText (filePins image) 4194304 value
    heapBase heapSize inputBase stackPointer input mode rs old FileOK
    ltac:(lia) Above (Nat.le_refl _) Room ltac:(lia) Select Serial Few)
    as [Start [Step Text Apart Call]].
  fold before in Start,Step,Text,Call. fold initial in Step,Text,Call.
  assert (Memory : dmem initial = dmem (callState (prior image 4194304 value
      heapBase heapSize inputBase stackPointer input
      (framed stackPointer (savedWords rs) (localFrame heapBase heapSize stackPointer mode old)))
      (returnPC 4194304))).
  { exact (same_stack image 4194304 value heapBase heapSize inputBase stackPointer
      input mode rs old). }
  destruct (loaded_continuation image checkerText (filePins image) 4194304 value
    heapBase heapSize inputBase stackPointer input
    (framed stackPointer (savedWords rs) (localFrame heapBase heapSize stackPointer mode old))
    FileOK (continuation_at _ _ Guard) ltac:(lia) Above (Nat.le_refl _) Room ltac:(lia))
    as [Code Separate].
  destruct (loaded_save image checkerText (filePins image) 4194304 value
    heapBase heapSize inputBase stackPointer input (savedWords rs)
    (localFrame heapBase heapSize stackPointer mode old) FileOK (saved_size rs)
    ltac:(lia) Above (Nat.le_refl _) Room ltac:(lia)) as [Data SaveApart].
  rewrite <- Memory in Code,Data.
  pose proof (incoming_call image 4194304 value heapBase heapSize inputBase stackPointer
    input mode rs old target High (start_word f value input mode rs d target Space)) as ReturnWord.
  pose proof (protected_triple 4194304 heapBase heapSize inputBase
    (pinPointer 4194304) stackPointer input (filePins image) (returnPC 4194304) initial
    (1499049 + 4194304) continuation (Z.of_nat (stackPointer+336)) (savedWords rs)
    (higher stackPointer (dmem initial))
    ltac:(lia) ltac:(unfold wordModulus; lia)
    Text Apart ltac:(lia) ltac:(rewrite continuation_size; unfold wordModulus; lia)
    Code Separate ltac:(lia) ltac:(rewrite saved_size; lia) Data SaveApart
    (higher_loaded stackPointer (dmem initial))
    (higher_apart stackPointer (dmem initial) heapBase heapSize inputBase (List.length input)
      (pinPointer 4194304) (List.length (filePins image)) ltac:(unfold inputBase in Room; lia) ltac:(lia)
      ltac:(apply Nat2Z.inj_le; rewrite Nat2Z.inj_add, pin_address, file_pins_size, stack_address by lia; lia)
      ltac:(lia)) Call) as Term.
  destruct (terminates_execution _ _ _ Term) as [bound All].
  unfold TailRun. cbv beta zeta. exists bound. intro bits.
  destruct (All bits) as (steps & final & rest & Limit & Exec & Return & Tail & Saved & HighBytes).
  pose proof (drive_call 4194304 before bits steps final rest (Step bits) Exec) as First.
  pose proof (@returned_stack _ _ _ _ _ (proj2 (proj1 (proj2 (proj1 Return))))) as Stack.
  assert (PC : final = State (machine final) (returnPC 4194304)).
  { rewrite <- (proj1 (proj1 (proj2 (proj1 Return)))). destruct final. reflexivity. }
  destruct (restore_tail 4194304 stackPointer (machine final) rest rs Tail Stack Saved)
    as (next & Last & Kept & SP & Arg & Status & Mem).
  assert (Through : drive numericExecute (Datatypes.S steps+10)
      (State before (callPC 4194304)) bits = Some (State next (printPC 4194304),rest)).
  { rewrite PC in First. exact (drive_more _ _ _ _ _ _ _ _ _ First Last). }
  assert (Enter : drive numericExecute 1 (State before (callPC 4194304)) bits =
      Some (State initial (startPC 4194304),bits)).
  { cbn [drive]. rewrite Step. reflexivity. }
  pose proof (retained_return stackPointer _ _ target High HighBytes ReturnWord) as Caller.
  assert (Pins : filePins image = filePins f) by exact (linked_pins f).
  rewrite Pins in Return.
  exists steps,final,rest,next. split; [exact Limit|].
  split; [exact (lift_caller _ _ _ _ (drive_more _ _ _ _ _ _ _ _ _ (Start bits)
    (lift_output _ _ _ _ (lift_drive _ _ _ _ Enter))))|].
  split; [exact (lift_caller _ _ _ _ (drive_more _ _ _ _ _ _ _ _ _ (Start bits)
    (lift_output _ _ _ _ (lift_drive _ _ _ _ First))))|].
  split; [exact (lift_caller _ _ _ _ (drive_more _ _ _ _ _ _ _ _ _ (Start bits)
    (lift_output _ _ _ _ (lift_drive _ _ _ _ Through))))|].
  split; [exact Return|]. unfold PrintEntry.
  split; [exact Kept|]. split; [exact SP|]. split; [rewrite SP; exact alignment|].
  split; [rewrite Mem,SP; exact Caller|]. split; [exact Arg|]. split; [exact Status|].
  split; [exact Mem|]. split.
  - rewrite Status,Arg. exact (register_accept _ _ _ _ _ _ _ _ _ _ _ Return).
  - exact (queue_iff _ _ _ _ _ Return Arg Status Mem).
Qed.

End AguaLELFTailABI.
Print Assumptions AguaLELFTailABI.sequential_tail.
