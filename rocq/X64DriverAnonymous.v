(** Native execution to the first call of intern_nanon, paired with
    the generated interpreter at the same pinned bytes. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Abi
  X64DeclineBytes X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes
  X64SetupGuardBytes X64SetupGuardAbi X64SetupStoreBytes X64SetupStoreSequence
  X64SetupStoreDriver X64SetupTailBytes X64CheckerStoreImage X64CheckerSetup
  X64CheckerEntry X64CheckerTrampoline X64CheckerEntryFrame X64EnterPrologueBytes
  X64CheckerCallBytes X64CheckerCallInput X64CheckerCodeFrame
  AguaL AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall
  AguaLAbiCallerLayout AguaLAbiGlobalCell AguaLAbiInitialHeap AguaLAbiModeSetup
  AguaLTrampolineInput AguaLTrampolineSetupInput AguaLTrampolineEntering
  AguaCheckerTable AguaCheckerAbi AguaCheckerInlinedPart005.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Abi
  X64DeclineBytes X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes
  X64SetupGuardBytes X64SetupGuardAbi X64SetupStoreBytes X64SetupStoreSequence
  X64SetupStoreDriver X64SetupTailBytes X64CheckerStoreImage X64CheckerSetup
  X64CheckerEntry X64CheckerTrampoline X64CheckerEntryFrame X64EnterPrologueBytes
  X64CheckerCallBytes X64CheckerCallInput X64CheckerCodeFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall
  AguaLAbiCallerLayout AguaLAbiGlobalCell AguaLAbiInitialHeap AguaLAbiModeSetup
  AguaLTrampolineInput AguaLTrampolineSetupInput AguaLTrampolineEntering.
From ConLeche Require Import AguaLCheckModeThree.
Import AguaLCheckModeThree.
From ConLeche Require Import X64CheckerDispatch X64CheckModeBytes X64CheckModeFrame
  X64CheckModeInput X64CheckModeRun AguaLCompileContext AguaLWFCalleeEntry
  AguaLTrampolineCaller AguaLPhysicalFrame AguaLStatementPost.
Import X64CheckerDispatch X64CheckModeBytes X64CheckModeFrame X64CheckModeInput
  X64CheckModeRun AguaLCompileContext AguaLWFCalleeEntry AguaLTrampolineCaller
  AguaLPhysicalFrame AguaLStatementPost.
From ConLeche Require Import X64CheckModeEntry X64CheckACapBytes X64CheckACapRun
  X64CheckACapInput AguaLAbiRegionMemory AguaLProtectedMemory.
Import X64CheckModeEntry X64CheckACapBytes X64CheckACapRun X64CheckACapInput
  AguaLAbiRegionMemory AguaLProtectedMemory.
From ConLeche Require Import X64DriverCapCall X64CapBodyBytes X64CapEpilogue
  X64CapELF X64CapReturn AguaLCheckLoadedCapacity AguaCheckerInlinedProgram.
Import X64DriverCapCall X64CapBodyBytes X64CapEpilogue X64CapELF X64CapReturn.
From ConLeche Require Import X64DriverCapReturn X64CapGroupRun X64CheckAPinBytes
  X64PinFrame X64CheckAPinStart AguaLCheckLoadedPins AguaLPhysicalCallPush
  X64PinObservation.
Import X64DriverCapReturn X64CapGroupRun X64CheckAPinBytes X64PinFrame
  X64CheckAPinStart AguaLCheckLoadedPins AguaLPhysicalCallPush X64PinObservation.
From ConLeche Require Import X64DriverPinStart X64PinLoopRun X64PinLoopExit
  X64PresizeBytes X64PresizeFrame X64PresizeFirst AguaCheckerInlinedData
  AguaLCheckLoadedPresize.
Import X64DriverPinStart X64PinLoopRun X64PinLoopExit
  X64PresizeBytes X64PresizeFrame X64PresizeFirst AguaLCheckLoadedPresize.
From ConLeche Require Import X64DriverPresize X64PresizeBodyBytes
  X64PresizeState X64PresizeRun.
Import X64DriverPresize X64PresizeBodyBytes X64PresizeState X64PresizeRun.
From ConLeche Require Import X64DriverPresizeReturn X64InternCallBytes AguaLCheckLoadedIntern
  AguaLCheckLoadedNames.
Import X64DriverPresizeReturn X64InternCallBytes AguaLCheckLoadedIntern AguaLCheckLoadedNames.
From ConLeche Require Import AguaLCompilerFuel X64Frames X64FullFrame X64CallHoare X64DriverInternCall
  X64InternEntryBytes X64InternEntrySteps AguaLStackFrames.
Import AguaLCompilerFuel X64Frames X64FullFrame X64CallHoare X64DriverInternCall
  X64InternEntryBytes X64InternEntrySteps AguaLStackFrames.
From ConLeche Require Import X64RomNamesBytes X64RomNamesHead X64RomNamesDispatch.
Import X64RomNamesBytes X64RomNamesHead X64RomNamesDispatch.
From ConLeche Require Import X64DriverRomNames X64RomNameBytes X64RomNameHead
  X64FirstRomName AguaLCheckLoadedReader.
Import X64DriverRomNames X64RomNameBytes X64RomNameHead X64FirstRomName
  AguaLCheckLoadedReader.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverAnonymous.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable initialHeap
  checkerGroups sequenceBytes AguaCheckerInlinedData0001 fullPresizeBytes
  presizeSteps AguaCheckerInlinedProgram AguaLCheckLoadedCapacity.loaded
  presized walkContinuation firstTraversal firstReaderResult
  ReachesPresize totalRun internRun internEntryRun romNamesRun.

Definition ReaderPlacement b base size sp :=
  forall i, (i < 148)%nat -> CodeOutside base size sp (romNameOffset b i).

Theorem checker_to_anonymous b d target base size ip pp sp input pins extra :
  AbiCall base size ip pp sp input pins target d ->
  driverNeed <= Z.of_nat size ->
  Z.of_nat (List.length input) < halfModulus ->
  Z.of_nat (List.length pins) < halfModulus ->
  RomNamesFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
  GuardImage b (dmem d) ->
  BytesAt (dmem d) (guardPC b 39) (sequenceBytes checkerGroups ++ tailBytes) ->
  CodePlacement b base size sp checkerGroups tailBytes ->
  BytesAt (dmem d) (enterPC b) dispatchBytes ->
  DispatchPlacement b base size sp ->
  CheckModeImage b (dmem d) -> ModeCodeOutside b base size sp ->
  CapImage b (dmem d) -> CapPlacement b base size sp ->
  BytesAt (dmem d) (capPC b) (map B capELFOctets) -> BodyPlacement b base size sp ->
  PinImage b (dmem d) -> PinPlacement b base size sp ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  TotalImage b (dmem d) -> TotalPlacement b base size sp ->
  InternImage b (dmem d) -> InternPlacement b base size sp ->
  InternEntryImage b (dmem d) -> InternEntryPlacement b base size sp ->
  RomNamesImage b (dmem d) -> RomNamesPlacement b base size sp ->
  RomNameImage b (dmem d) -> ReaderPlacement b base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReachesPresize b d (fun initial s =>
    (forall k, checkResult input pins k =
      if 21375 <? Z.of_nat (Datatypes.S (Datatypes.S k))
      then walkContinuation input pins initial k else AguaL.Error AguaL.OutOfFuel) /\
    (forall k, firstTraversal input pins (Datatypes.S (Datatypes.S (Datatypes.S k))) =
      match firstReaderResult input pins k with
      | AguaL.Error e => AguaL.Error e
      | AguaL.Ok (values,m') =>
          if AguaL.bound (W 1) (AguaL.words m' (AguaL.tier0 128)) then
            singleton (walkNames (Datatypes.S (Datatypes.S k))
              (nameCursor values) (W 50) (W 2) (vectorStore m' (W 1) values))
          else AguaL.Error AguaL.OutOfBounds
      end) /\
    totalRun b (presizeSteps input pins)
      (fun t => PresizeResult b G (AguaLCheckLoadedCapacity.loaded input pins) (machine s) t /\
        internRun b 4 (fun u => AtIntern b G (presized input pins) (machine t) u /\
          (forall q, CodeOutside base size sp q -> dmem (machine u) q = dmem d q) /\
          internEntryRun b 13 (fun v => AtRomNames b G (presized input pins) v /\
            CallerKept (dmem (machine u)) v /\
            (forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q) /\
            romNamesRun b 14 (fun w =>
              AtRomName b G (presized input pins)
                (W 0) (W 51) (W 1) (afterRomNamesCall b) (machine v) w /\
              ReachesAnonymous b G (presized input pins) w) v) u) t) s).
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next Placed Entry
    EntryPlace Names NamesPlace Bytes Safe G.
  pose proof (checker_to_rom_name b d target base size ip pp sp input pins extra
    Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next Placed Entry
    EntryPlace Names NamesPlace) as Run.
  eapply reaches_post; [|exact Run].
  intros initial s [Source BodyRun]. split; [exact Source|].
  split; [intro k; exact (traversal_first_reader input pins extra k Equal)|].
  eapply total_post; [|exact BodyRun].
  intros t [Post Invoke]. split; [exact Post|].
  eapply intern_post; [|exact Invoke].
  intros u [At [Frame Step]]. split; [exact At|]. split; [exact Frame|].
  eapply intern_entry_post; [|exact Step].
  intros v [Ready [Saved [Kept Reader]]]. split; [exact Ready|].
  split; [exact Saved|]. split; [exact Kept|].
  eapply names_post_mono; [|exact Reader].
  intros w Entered. split; [exact Entered|].
  refine (first_reader_through_anon b G input pins extra v w
    (checker_trampoline_layout d target base size ip pp sp input pins Call Size)
    eq_refl Equal Ready Entered _ _).
  - intros i I. exact (body_off_stack d target base size ip pp sp input pins _
      Call Size (Safe i I)).
  - intros i x Cell.
    assert (I : (i < List.length (map B romNameBytes))%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    exact (eq_trans (Kept _ (Safe i I)) (Bytes i x Cell)).
Qed.

End X64DriverAnonymous.
Print Assumptions X64DriverAnonymous.checker_to_anonymous.
