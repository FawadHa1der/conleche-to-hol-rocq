(** A single checker run preserves the original ELF, relocated slots,
    the saved words and the incoming return address. Only the actual
    suffix at the serial CALL is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64CodeOverlay X64AbiOverlay X64TextImage
  X64ELFMapping X64ELFMainCall X64OutputSteps X64OutputFrame X64MainTail X64Resident
  X64MainReturnFrame X64MainJointFrame X64MainEntryMemory X64MainStreamUpper
  X64MainBufferedABI X64MainEntryUpper X64MainBufferedImage X64ExecutionBound X64NumericExecution
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLELFMainCall AguaLELFTailImage AguaLELFCallerStack
  AguaLELFWholeImage AguaLCheckerImage AguaLNumericChecker AguaLCheckerABIResult
  AguaLProtectedImage AguaLProtectedTriple.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64CodeOverlay X64AbiOverlay X64TextImage
  X64ELFMapping X64ELFMainCall X64OutputSteps X64OutputFrame X64MainTail X64Resident
  X64MainReturnFrame X64MainJointFrame X64MainEntryMemory X64MainStreamUpper
  X64MainBufferedABI X64MainEntryUpper X64MainBufferedImage X64ExecutionBound X64NumericExecution
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLELFMainCall AguaLELFTailImage AguaLELFCallerStack
  AguaLELFWholeImage AguaLCheckerImage AguaLNumericChecker AguaLCheckerABIResult
  AguaLProtectedImage AguaLProtectedTriple.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFBufferedProtected.

Local Opaque W U numericExecute checkerText allocBase allocSize inputAddr pinPointer.

Lemma buffered_continuation b sp input (pins : list byte) :
  Reserve b sp input -> Z.of_nat (List.length pins) = 1441908 ->
  TextApart (1499049+b) (List.length continuation)
    (allocBase b input) allocSize (inputAddr b) (List.length input)
    (pinPointer b) (List.length pins) sp.
Proof.
  intros Room Size x At. destruct (bounds _ _ _ Room) as (Base & Fit & Space).
  destruct Room as [(Low & Above & Top) _]. pose proof (pin_address b Low).
  unfold AbiAddress in At. rewrite address_value by lia. rewrite continuation_size. lia.
Qed.

Definition Protected f b value sp input pins old rs entry final :=
  CheckerReturn b (allocBase b input) allocSize (inputAddr b) (pinPointer b) sp
    input pins entry (returnPC b) final /\
  DriverOutcome entry (returnPC b) input pins final /\
  BytesAt (dmem (machine final)) (returnPC b) continuation /\
  BytesAt (dmem (machine final)) (address (sp+336)) (savedWords rs) /\
  ImageAt f b (dmem (machine final)) /\
  Resident b (origin f b value sp input old) (dmem (machine final)) /\
  LoadedImage (higher sp (dmem entry)) (dmem (machine final)).

Theorem protected_return f b value sp input pins old rs target entry tail :
  GuardFile f checkerText -> Reserve b sp input -> StackTop sp ->
  Z.of_nat (List.length pins) = 1441908 ->
  Tracks f b value sp input old entry ->
  BufferedABI b sp input pins checkerText entry ->
  CallerWords sp rs target (dmem entry) ->
  exists steps final rest,
    drive numericExecute steps (State entry (startPC b)) tail = Some (final,rest) /\
    Protected f b value sp input pins old rs entry final.
Proof.
  intros File Room Top Size Frame (Text & Apart & Call) [Saved _].
  destruct (entry_images _ _ _ _ _ _ _ _ (checker_slices_at _ _ File)
    (proj1 Room) Frame) as [Image Initial].
  pose proof (proj1 Room) as (Low & Above & Fit). unfold StackTop in Top.
  pose proof (to_bytes f b _ 1499049 1494953 continuation Image
    (continuation_at _ _ File) ltac:(intros i I; change (i<28)%nat in I;
      unfold Offsets; lia)) as Moves.
  pose proof (higher_loaded sp (dmem entry)) as IncomingWord.
  pose proof (extra_loaded b (dmem entry)) as Installed.
  pose proof (protected_triple b (allocBase b input) allocSize (inputAddr b)
    (pinPointer b) sp input pins (returnPC b) entry
    (1499049+b) continuation (Z.of_nat (sp+336)) (savedWords rs)
    (AguaLProtectedImage.overlay (extraImage b (dmem entry)) (higher sp (dmem entry)))
    Low ltac:(lia) Text Apart ltac:(lia) ltac:(rewrite continuation_size; lia)
    Moves (buffered_continuation b sp input pins Room Size)
    ltac:(lia) ltac:(rewrite saved_size; lia) Saved
    (buffered_separation b sp input pins rs Room Size)
    (AguaLProtectedImage.loaded _ _ _ Installed IncomingWord)
    (AguaLProtectedImage.apart _ _ _ _ _ _ _ _ _
      (buffered_extra b sp input pins _ Room Size)
      (buffered_higher b sp input pins _ Room Size)) Call) as Term.
  destruct (terminates_execution _ _ _ Term) as [bound Run].
  destruct (Run tail) as (steps & final & rest & Limit & Execute & Return &
    After & Popped & Both).
  destruct (AguaLProtectedImage.split_loaded _ _ _ _ Installed IncomingWord Both)
    as [Preserved Higher].
  pose proof (retain f b _ _ Low ltac:(lia) Image Preserved) as FinalImage.
  pose proof (resident_retained b _ _ Low ltac:(lia) Preserved) as Kept.
  exists steps,final,rest. split; [exact Execute|].
  split; [exact Return|]. split; [exact (driver_outcome _ _ _ _ _ _ _ _ _ _ _ Call Return)|].
  split; [exact After|]. split; [exact Popped|]. split; [exact FinalImage|].
  split; [exact (resident_trans b _ _ _ Initial Kept)|exact Higher].
Qed.

End AguaLELFBufferedProtected.
