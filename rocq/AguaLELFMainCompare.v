(** Classify the option from seven original bytes, using the literal
    in the loaded checker file and the exact strncmp CALL state.
    The external service is specified up to its final RET. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64ExecutionBound X64CallHoare X64MainMoves
  X64OutputSteps X64OutputFrame X64OutputExecution X64CallerExecution X64PLTExecution
  X64MainTail X64MainReturnFrame X64MainPrologue X64MainArgv
  X64ELFMapping X64ELFCall X64ELFMainCall X64ELFContent X64ELFRelocations
  X64ELFSparse X64ELFRequestPieces AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLCheckerImage AguaLELFCallerStack AguaLELFChecker AguaLELFWholeImage AguaLELFRequestImage
  AguaLELFMainPrologue AguaLELFMainArgv X64MainAdvance X64MainTest32
  X64MainArgvBranch X64MainArgvReturn X64MainCompareBytes.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64ExecutionBound X64CallHoare X64MainMoves
  X64OutputSteps X64OutputFrame X64OutputExecution X64CallerExecution X64PLTExecution
  X64MainTail X64MainReturnFrame X64MainPrologue X64MainArgv
  X64ELFMapping X64ELFCall X64ELFMainCall X64ELFContent X64ELFRelocations
  X64ELFSparse X64ELFRequestPieces AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLCheckerImage AguaLELFCallerStack AguaLELFChecker AguaLELFWholeImage AguaLELFRequestImage
  AguaLELFMainPrologue AguaLELFMainArgv X64MainAdvance X64MainTest32
  X64MainArgvBranch X64MainArgvReturn X64MainCompareBytes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFMainCompare.

Lemma option_gap :
  forallb (clearOf 1494215 1494240) (ByOffset.sort pieces) = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque stackPointer linked pieces W U pltExecute testExecute store.

Lemma linked_option f :
  FileAt f 1494215 optionText -> FileAt (linked (octet f)) 1494215 optionText.
Proof.
  exact (linked_slice f 1494215 1494240 optionText ltac:(lia) ltac:(lia)
    ltac:(rewrite option_size; reflexivity) option_gap).
Qed.

(** The argument string may live anywhere outside the installed
    segments and the specific PUSH and CALL writes. *)
Definition ExternalPrefix arg :=
  forall i, (i < 7)%nat ->
    (U (offset arg i) < 4194304 \/ 2642696 + 4194304 <= U (offset arg i)) /\
    Outside stackPointer (offset arg i) /\
    (forall j, (j < 8)%nat -> offset arg i <> offset (address stackPointer) j).

Lemma unchanged_prefix f value d target after arg :
  Prepared f value d target after -> ExternalPrefix arg ->
  (BytesAt (dmem (comparison 4194304 after arg)) arg prefix <->
   BytesAt (dmem d) arg prefix).
Proof.
  intros (Frame & Keep & _) Gap.
  assert (SP : callSP after = address stackPointer).
  { unfold callSP. rewrite (proj1 Frame). apply push_address. }
  assert (Same : forall i, (i < 7)%nat ->
    dmem (comparison 4194304 after arg) (offset arg i) = dmem d (offset arg i)).
  { intros i I. destruct (Gap i I) as [Clear [Save Slot]].
    change (store 8 (dmem after) (callSP after) (U (site 4194304 1498311))
      (offset arg i) = dmem d (offset arg i)).
    rewrite SP. refine (eq_trans (@store_word_frame (dmem after) (address stackPointer) (site 4194304 1498311) (offset arg i) Slot) _).
    refine (eq_trans (Keep _ Save) _).
    exact (installed_outside _ _ _ _ _ _ (file_ok f) Clear). }
  split; intros Read i x At;
    assert (Bound : (i < List.length prefix)%nat)
      by (apply nth_error_Some; rewrite At; discriminate).
  - rewrite <- (Same _ Bound). exact (Read i x At).
  - rewrite (Same _ Bound). exact (Read i x At).
Qed.

Theorem classify f value d target arg bits :
  Ready f d target -> FileAt f 3764 jobsText -> FileAt f 1494215 optionText ->
  2 <= argc d -> ExternalWord (offset (regs d RSI) 8) ->
  load 8 (dmem d) (offset (regs d RSI) 8) = Some (U arg) ->
  (exists v, load 8 (dmem d) (address stackPointer) = Some v) ->
  ExternalPrefix arg ->
  exists after sent,
    drive testExecute 16 (atMain f value d) bits =
      Some (State sent (site 4194304 2633280),bits) /\
    Prepared f value d target after /\ SavedFrame d target sent /\
    sent = comparison 4194304 after arg /\
    regs sent RDI = arg /\ regs sent RSI = site 4194304 3764 /\ regs sent RDX = W 7 /\
    forall stop p, CompareFrame 4194304 sent stop p -> ComparisonResult sent stop ->
      (low stop RAX = 0 <-> BytesAt (dmem d) arg prefix) /\
      (~ BytesAt (dmem d) arg prefix ->
        noOption (linked (octet f)) 4194304 after arg stop p bits) /\
      (BytesAt (dmem d) arg prefix ->
        strtolRequest (linked (octet f)) 4194304 after arg stop p bits).
Proof.
  intros Pre Text Code Count Away Read Owned Gap.
  destruct (compare_request f value d target arg bits Pre Text Count Away Read Owned)
    as (after & sent & _ & Setup & Steps & Saved & StateEq & Ptr & Pattern & Len &
        _ & _ & _ & _ & _ & Image & Jobs).
  exists after, sent.
  split; [exact (lift_loop _ _ _ _ (lift_plt _ _ _ _ Steps))|].
  split; [exact Setup|]. split; [exact Saved|]. split; [exact StateEq|].
  split; [exact Ptr|]. split; [exact Pattern|]. split; [exact Len|].
  intros stop p Frame Result.
  pose proof (result_iff sent stop arg 4194304 Ptr Pattern Jobs Result) as Zero.
  change (sent = comparison 4194304 after arg) in StateEq.
  rewrite StateEq in Zero, Image, Frame.
  rewrite (unchanged_prefix f value d target after arg Setup Gap) in Zero.
  assert (SP : callSP after = address stackPointer).
  { unfold callSP. rewrite (proj1 (proj1 Setup)). apply push_address. }
  destruct stack_bounds as [Top Fit].
  destruct (successors (linked (octet f)) 4194304 stackPointer after arg stop p bits
    ltac:(lia) Top ltac:(lia) SP Image (linked_option _ Code) Frame) as [Miss Hit].
  split; [exact Zero|]. split.
  - intros Other. apply Miss. intro Equal. exact (Other (proj1 Zero Equal)).
  - intro Match. exact (Hit (proj2 Zero Match)).
Qed.

End AguaLELFMainCompare.
Print Assumptions AguaLELFMainCompare.classify.
