(** Execute the numeric checker on the entry produced by buffered
    input, without reloading the file or resetting the bit stream.
    Boundary: return from ca_start, including resource decline. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64ExecutionBound
  X64ELFMapping X64ELFMainCall X64OutputSteps X64NumericExecution X64OutputExecution
  X64MainMoves X64CallerExecution X64PLTExecution X64MainAdvance X64MainTest32
  X64MainDec32 X64MainMapDecode X64MainCloseDecode X64MainReadNop
  X64MainJointFrame X64MainJointWitness X64MainRegionFrame X64MainEntryMemory
  X64MainBufferedABI X64MainBufferedEntry
  AguaLELFMainCall AguaLELFWholeImage AguaLCheckerImage AguaLNumericChecker
  AguaLCheckerABIResult AguaLDriverPhaseHeap AguaLELFJointImage.
Import ListNotations X64Words X64 X64SetupStoreBytes X64ExecutionBound
  X64ELFMapping X64ELFMainCall X64OutputSteps X64NumericExecution X64OutputExecution
  X64MainMoves X64CallerExecution X64PLTExecution X64MainAdvance X64MainTest32
  X64MainDec32 X64MainMapDecode X64MainCloseDecode X64MainReadNop
  X64MainJointFrame X64MainJointWitness X64MainRegionFrame X64MainEntryMemory
  X64MainBufferedABI X64MainBufferedEntry
  AguaLELFMainCall AguaLELFWholeImage AguaLCheckerImage AguaLNumericChecker
  AguaLCheckerABIResult AguaLDriverPhaseHeap AguaLELFJointImage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFBufferedExecution.

Local Opaque W U readExecute numericExecute checkerText filePins jointFile demoStack demoData
  allocBase allocSize inputAddr pinPointer.

Lemma lift_numeric n s bs r :
  drive numericExecute n s bs = Some r ->
  drive readExecute n s bs = Some r.
Proof.
  intro Run. apply lift_close, lift_map, lift_argv, lift_test, lift_loop,
    lift_plt, lift_caller, lift_output, lift_drive. exact Run.
Qed.

Definition Returned b sp input pins caller tail entry :=
  exists steps final rest,
    drive numericExecute steps (State entry (startPC b)) tail = Some (final,rest) /\
    drive readExecute (10+steps) (State caller (site b 1498871)) tail = Some (final,rest) /\
    CheckerReturn b (allocBase b input) allocSize (inputAddr b) (pinPointer b) sp
      input pins entry (returnPC b) final /\
    DriverOutcome entry (returnPC b) input pins final /\
    AguaLDriverPhaseHeap.Reply (allocBase b input) (inputAddr b) (pinPointer b)
      input pins (machine final).

Lemma return_to_main b sp mode input pins caller tail entry :
  StackRoom b sp -> IssuedSerial b sp mode input caller tail entry ->
  BufferedABI b sp input pins checkerText entry ->
  Returned b sp input pins caller tail entry.
Proof.
  intros (Low & Above & Top) [Call _] (Text & Apart & ABI).
  assert (High : 2633170+b < wordModulus) by lia.
  destruct (checker_finite_execution b (allocBase b input) allocSize (inputAddr b)
    (pinPointer b) sp input pins (returnPC b) entry Low High Text Apart ABI) as [bound Run].
  destruct (Run tail) as (steps & final & rest & _ & Execute & Result).
  change (drive numericExecute steps (State entry (startPC b)) tail = Some (final,rest)) in Execute.
  exists steps,final,rest. split; [exact Execute|]. split.
  - exact (X64MainMoves.drive_more readExecute 10 steps _ _ _ _ _ _ Call
      (lift_numeric _ _ _ _ Execute)).
  - split; [exact Result|]. split.
    + exact (driver_outcome _ _ _ _ _ _ _ _ _ _ _ ABI Result).
    + exact (checker_reply _ _ _ _ _ _ _ _ _ _ _ Result).
Qed.

Definition BufferedReturn f b value sp mode path desc input d bits pins :=
  exists caller tail entry,
    Reached f b value sp mode path desc input d bits caller tail entry /\
    BufferedABI b sp input pins checkerText entry /\
    Returned b sp input pins caller tail entry.

Theorem joint_return other b value sp mode path desc input d bits :
  Reserve b sp input -> jobs mode < 2 ->
  BufferedReturn (jointFile other) b value sp mode path desc input d bits
    (filePins (jointFile other)).
Proof.
  intros Room Few.
  destruct (joint_image other) as ([Guard _] & _ & File).
  pose proof (proj1 (whole_slices (jointFile other) checkerText Guard checker_extent)) as Main.
  destruct Main as [Binary _ _ Pins Length].
  destruct (buffered_entry (jointFile other) checkerText (filePins (jointFile other))
    b value sp mode path desc input d bits Binary checker_extent Pins Length File Room Few)
    as (caller & tail & entry & Path & ABI).
  exists caller,tail,entry. split; [exact Path|]. split; [exact ABI|].
  destruct Path as (out & closed & pc & rest & _ & _ & Issue & _).
  exact (return_to_main _ _ _ _ _ _ _ _ (proj1 Room) Issue ABI).
Qed.

Theorem original_pins f b value sp mode path desc input d bits :
  Reserve b sp input -> jobs mode < 2 ->
  BufferedReturn (jointFile (octet f)) b value sp mode path desc input d bits (filePins f).
Proof.
  intros Room Few. rewrite <- (joint_pins f).
  exact (joint_return (octet f) b value sp mode path desc input d bits Room Few).
Qed.

Corollary demo_return :
  let f := jointFile (fun _ => B 0) in
  BufferedReturn f 4194304 (fun _ => W 0) demoStack (W 1) (W 0) (W 3)
    pairInput demoData (fun _ => false) (filePins f).
Proof.
  exact (joint_return (fun _ => B 0) 4194304 (fun _ => W 0) demoStack
    (W 1) (W 0) (W 3) pairInput demoData (fun _ => false) demo_reserve single_job).
Qed.

End AguaLELFBufferedExecution.
Print Assumptions AguaLELFBufferedExecution.joint_return
  AguaLELFBufferedExecution.original_pins AguaLELFBufferedExecution.demo_return.
