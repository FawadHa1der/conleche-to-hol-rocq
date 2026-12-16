(** The default main branch from its saved job count to the output PLT.
    All traces start from the same state with arbitrary argument registers.
    The only representatives of the already-read input are R15, R14 and
    its bytes. The stack frame is built from the six callee-save images. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CallHoare X64MainMoves X64ELFMapping X64ELFMainCall X64PrintGuard
  X64OutputSteps X64OutputExecution X64OutputBytes X64OutputBoundary X64OutputReturn X64OutputFrame
  X64CallerBytes X64CallerExecution AguaLELFCallerStack AguaLELFCallerReady
  AguaLPhysicalLayout AguaLAbiCall AguaLNumericChecker AguaLELFMainCall
  AguaLELFChecker AguaLELFVerdict AguaLELFWholeGuard AguaLELFWholeImage
  AguaLCheckerImage AguaLProcessStatus AguaLPendingDriver AguaLELFOutput.
Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CallHoare X64MainMoves X64ELFMapping X64ELFMainCall X64PrintGuard
  X64OutputSteps X64OutputExecution X64OutputBytes X64OutputBoundary X64OutputReturn X64OutputFrame
  X64CallerBytes X64CallerExecution AguaLELFCallerStack AguaLELFCallerReady
  AguaLPhysicalLayout AguaLAbiCall AguaLNumericChecker AguaLELFMainCall
  AguaLELFChecker AguaLELFVerdict AguaLELFWholeGuard AguaLELFWholeImage
  AguaLCheckerImage AguaLProcessStatus AguaLPendingDriver AguaLELFOutput.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import X64Resident.
Import X64Resident.
From ConLeche Require Import X64MainReturnFrame.
Import X64MainReturnFrame.
Module AguaLELFCallerOutput.

Local Opaque heapBase heapSize stackPointer checkerText filePins outputExecute numericExecute
  callerExecute caller mainEntry.

Definition CallerExecution image value input mode rs d :=
  let start := caller image 4194304 value heapBase heapSize inputBase stackPointer input mode rs d in
  let first := State start (site 4194304 1498871) in
  let before := mainEntry image 4194304 value heapBase heapSize inputBase stackPointer input mode rs d in
  let initial := callState before (returnPC 4194304) in
  let pins := filePins image in
  AbiCall heapBase heapSize inputBase (pinPointer 4194304) stackPointer
    input pins (returnPC 4194304) initial /\
  exists bound, forall bits, exists steps final rest branch n out last,
    (steps <= bound)%nat /\ (n <= 25)%nat /\
    drive callerExecute 9 first bits = Some (State before (callPC 4194304),bits) /\
    drive callerExecute 10 first bits = Some (State initial (startPC 4194304),bits) /\
    drive callerExecute (9+Datatypes.S steps) first bits = Some (final,rest) /\
    drive callerExecute (9+(Datatypes.S steps+10+5)) first bits =
      Some (branch,skip (skip rest)) /\
    drive callerExecute (9+(Datatypes.S steps+10+5+n)) first bits = Some (out,last) /\
    (pc branch = W (1499863+4194304) <->
      regs (machine final) RDX <> W 1 /\ CompletedPending input pins) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
      input pins initial (returnPC 4194304) final /\
    Evidence heapBase inputBase (pinPointer 4194304) input pins (machine final) /\
    Exact input pins (machine final) /\
    regs (machine branch) RDI = regs (machine final) RAX /\
    regs (machine branch) RSI = regs (machine final) RDX /\
    expectedStatus (machine branch) = exitCode (machine final) /\
    ImageAt image 4194304 (dmem (machine branch)) /\
    ImageAt image 4194304 (dmem (machine out)) /\
    Output 4194304 (machine branch) out /\
    regs (machine out) RSP = callSP (machine branch) /\
    load 8 (dmem (machine out)) (callSP (machine branch)) =
      Some (U (returnPoint 4194304 (machine branch))) /\
    Resident 4194304 (dmem initial) (dmem (machine out)) /\
    CallFrame stackPointer (dmem initial) (machine branch) out /\
    (forall resumed target choices, LibraryReturn 4194304 out resumed target ->
      exists m e tail, (m <= 4)%nat /\
        drive callerExecute m resumed choices = Some (State e target,tail) /\
        regs e RAX = W (exitCode (machine final)) /\
        regs e RSP = add (add (regs (machine branch) RSP) (W 8)) (W 8) /\
        dmem e = dmem (machine resumed)).

Theorem caller_guard image value input mode rs d :
  GuardFile image checkerText ->
  FileAt image 1494775 selectText -> FileAt image 1494933 serialText ->
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  let start := caller image 4194304 value heapBase heapSize inputBase stackPointer input mode rs d in
  let before := mainEntry image 4194304 value heapBase heapSize inputBase stackPointer input mode rs d in
  (forall bits, drive callerExecute 9 (State start (site 4194304 1498871)) bits =
      Some (State before (callPC 4194304),bits)) /\
  AguaLELFMainCall.Ready 4194304 heapBase heapSize inputBase stackPointer
    input (filePins image) checkerText before /\
  GuardFrom image input (filePins image) before.
Proof.
  intros FileOK Select Serial Space Few start before.
  destruct (whole_slices image checkerText FileOK checker_extent) as [Image Window].
  assert (Above : 2642696 + 4194304 <= Z.of_nat heapBase) by (rewrite heap_address; lia).
  assert (Top : Z.of_nat (stackPointer + 384) < wordModulus).
  { rewrite Nat2Z.inj_add, stack_address. unfold wordModulus. lia. }
  assert (Room : (inputBase + List.length input + 24 <= stackPointer)%nat).
  { apply Nat2Z.inj_le. unfold inputBase.
    rewrite !Nat2Z.inj_add, heap_address, allocation_size, stack_address. lia. }
  destruct (caller_ready image checkerText (filePins image) 4194304 value heapBase heapSize
    inputBase stackPointer input mode rs d Image ltac:(lia) Above (Nat.le_refl _) Room Top
    Select Serial Few) as [Start Ready].
  split; [exact Start|]. split; [exact Ready|].
  exact (guard_from image value input (filePins image) (savedWords rs) (fileGap image)
    (localFrame heapBase heapSize stackPointer mode d) before Space (saved_size rs)
    (file_gap_size image) Image Window Ready (same_stack image 4194304 value heapBase heapSize
      inputBase stackPointer input mode rs d)).
Qed.

Theorem caller_output image value input mode rs d :
  GuardFile image checkerText ->
  FileAt image 1494775 selectText -> FileAt image 1494933 serialText ->
  FileAt image 1495731 outputText ->
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  CallerExecution image value input mode rs d.
Proof.
  intros FileOK Select Serial Slice Space Few.
  destruct (caller_guard image value input mode rs d FileOK Select Serial Space Few)
    as (Start & [Call _ _ ABI] & Guard).
  pose proof (output_from_guard image input _ Slice Guard) as OutputOK.
  unfold OutputFrom in OutputOK. cbv beta zeta in OutputOK.
  destruct OutputOK as [bound Run].
  cbv beta delta [CallerExecution]. intros start first before initial pins.
  split; [exact ABI|]. exists bound. intro bits.
  destruct (Run bits) as
    (steps & final & rest & branch & n & out & last & Limit & Cost & Check & Reach & Send &
     Accept & Return & EvidenceOK & Status & Arg1 & Arg2 & Exit & Image & AtCall & Result & Stack & Ret & Kept & Words & Library).
  assert (Enter : drive numericExecute 1 (State before (callPC 4194304)) bits =
    Some (State initial (startPC 4194304),bits)).
  { unfold before. cbn [drive]. rewrite Call. reflexivity. }
  exists steps,final,rest,branch,n,out,last.
  split; [exact Limit|]. split; [exact Cost|]. split; [exact (Start bits)|].
  split; [exact (drive_more _ _ _ _ _ _ _ _ _ (Start bits)
    (lift_output _ _ _ _ (lift_drive _ _ _ _ Enter)))|].
  split; [exact (drive_more _ _ _ _ _ _ _ _ _ (Start bits)
    (lift_output _ _ _ _ (lift_drive _ _ _ _ Check)))|].
  split; [exact (drive_more _ _ _ _ _ _ _ _ _ (Start bits)
    (lift_output _ _ _ _ (lift_drive _ _ _ _ Reach)))|].
  split; [exact (drive_more _ _ _ _ _ _ _ _ _ (Start bits) (lift_output _ _ _ _ Send))|].
  split; [exact Accept|]. split; [exact Return|]. split; [exact EvidenceOK|].
  split; [exact Status|]. split; [exact Arg1|]. split; [exact Arg2|]. split; [exact Exit|].
  split; [exact Image|]. split; [exact AtCall|].
  split; [exact Result|]. split; [exact Stack|]. split; [exact Ret|].
  split; [exact Kept|].
  split; [exact Words|].
  intros resumed target choices Resume.
  destruct (Library resumed target choices Resume) as (m & e & tail & Bound & RunTail & Facts).
  exists m,e,tail. split; [exact Bound|]. split; [exact (lift_output _ _ _ _ RunTail)|exact Facts].
Qed.

(** In the absence of a --jobs argument, the saved count is zero. *)
Theorem default_caller image value input rs d :
  GuardFile image checkerText ->
  FileAt image 1494775 selectText -> FileAt image 1494933 serialText ->
  FileAt image 1495731 outputText ->
  Z.of_nat (List.length input) <= 64110976827376 ->
  CallerExecution image value input (W 0) rs d.
Proof.
  intros FileOK Select Serial Slice Space.
  exact (caller_output image value input (W 0) rs d FileOK Select Serial Slice Space
    ltac:(change (0 < 2); lia)).
Qed.

End AguaLELFCallerOutput.
Print Assumptions AguaLELFCallerOutput.caller_output AguaLELFCallerOutput.default_caller.
