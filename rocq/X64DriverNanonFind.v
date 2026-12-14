(** Continue the physical call through the persistent lookup dispatch.
    The postcondition parameter lets later callee proofs extend this
    path without replaying the descent through all the outer callers. *)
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
From ConLeche Require Import X64DriverAnonymous X64RomNameDispatch
  X64InternNanonBytes X64InternNanonHead.
Import X64DriverAnonymous X64RomNameDispatch X64InternNanonBytes X64InternNanonHead.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverNanonFind.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable initialHeap
  checkerGroups sequenceBytes AguaCheckerInlinedData0001 fullPresizeBytes
  presizeSteps AguaCheckerInlinedProgram AguaLCheckLoadedCapacity.loaded
  presized walkContinuation firstTraversal firstReaderResult
  ReachesPresize totalRun internRun internEntryRun romNamesRun romNameRun internNanonRun.

Definition NanonPlacement b base size sp :=
  forall i, (i < 305)%nat -> CodeOutside base size sp (internNanonOffset b i).

Definition AtFirstFind b G m origin s :=
  AtNanonFind b G m (afterAnonCall b) origin s /\
  U (regs (machine s) RSP) - Z.of_nat (stackLow G) = 1073741360 /\
  U (regs (machine s) R14) = 4611686018427366517.

Definition ToFirstFind b G m (Q : state -> Prop) w :=
  romNameRun b 36 (fun t => exists r,
    AtTagCall b G m (W 0) (afterRomNameCall b) (B 1) (machine w) r /\
    AtTagCall b G m (W 1) (afterParentCall b) (B 0) (machine r) t /\
    internNanonRun b 12 (fun x => AtFirstFind b G m (machine t) x /\ Q x) t) w.

Lemma extend_first_find b G m v w (Q : state -> Prop) :
  LayoutOk G -> AtRomNames b G m v ->
  AtRomName b G m (W 0) (W 51) (W 1) (afterRomNamesCall b) (machine v) w ->
  InternNanonOffStack b G -> InternNanonImage b (dmem (machine v)) ->
  (forall t x, AtFirstFind b G m (machine t) x ->
    (forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine x) q = dmem (machine v) q) ->
    Q x) ->
  ReachesAnonymous b G m w -> ToFirstFind b G m Q w.
Proof.
  intros Layout Names Reader Apart Image Next Read.
  eapply rom_name_post; [|exact Read].
  intros t [r [Parent Anon]]. exists r. split; [exact Parent|]. split; [exact Anon|].
  pose proof (names_distance _ _ _ _ Names) as D1.
  pose proof (names_fuel _ _ _ _ Names) as F1.
  pose proof (reader_distance _ _ _ _ _ _ _ _ _ Reader) as D2.
  pose proof (reader_fuel _ _ _ _ _ _ _ _ _ Reader) as F2.
  pose proof (tc_distance _ _ _ _ _ _ _ _ Parent) as D3.
  pose proof (tc_fuel _ _ _ _ _ _ _ _ Parent) as F3.
  pose proof (tc_distance _ _ _ _ _ _ _ _ Anon) as D4.
  pose proof (tc_fuel _ _ _ _ _ _ _ _ Anon) as F4.
  assert (Kept : forall q, ~ InStack G (Z.to_nat (U q)) ->
      dmem (machine t) q = dmem (machine v) q).
  { intros q Out.
    rewrite (tc_keep _ _ _ _ _ _ _ _ Anon q (or_introl Out)),
      (tc_keep _ _ _ _ _ _ _ _ Parent q (or_introl Out)).
    exact (reader_keep _ _ _ _ _ _ _ _ _ Reader q (or_introl Out)). }
  assert (Bytes : InternNanonImage b (dmem (machine t))).
  { intros i value Cell.
    assert (I : (i < List.length (map B internNanonBytes))%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    exact (eq_trans (Kept _ (Apart i I)) (Image i value Cell)). }
  pose proof (first_nanon_entry b G m _ _ _ t Anon ltac:(lia) Bytes) as Entry.
  eapply intern_nanon_post; [|exact (intern_nanon_find b G m _ t Layout Apart Entry ltac:(lia))].
  intros x Find.
  assert (At : AtFirstFind b G m (machine t) x).
  { pose proof (find_distance _ _ _ _ _ _ Find) as D5.
    pose proof (find_fuel _ _ _ _ _ _ Find) as F5.
    split; [exact Find|]. split; lia. }
  split; [exact At|]. apply (Next t x At). intros q Out.
  rewrite (find_keep _ _ _ _ _ _ Find q (or_introl Out)). exact (Kept q Out).
Qed.

Definition ThroughFind b d G base size sp input pins (Q : state -> Prop) :=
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
              ToFirstFind b G (presized input pins) Q w) v) u) t) s).

Theorem checker_to_nanon_find b d target base size ip pp sp input pins extra :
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
  InternNanonImage b (dmem d) -> NanonPlacement b base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  forall Q : state -> Prop,
  (forall t x, AtFirstFind b G (presized input pins) (machine t) x ->
    (forall q, CodeOutside base size sp q -> dmem (machine x) q = dmem d q) -> Q x) ->
  ThroughFind b d G base size sp input pins Q.
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next Placed Entry
    EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace G Q NextProof.
  pose proof (checker_to_anonymous b d target base size ip pp sp input pins extra
    Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next Placed Entry
    EntryPlace Names NamesPlace Bytes Safe) as Run.
  unfold ThroughFind. eapply reaches_post; [|exact Run].
  intros initial s [Source [Traversal BodyRun]]. split; [exact Source|].
  split; [exact Traversal|].
  eapply total_post; [|exact BodyRun].
  intros t [Post Invoke]. split; [exact Post|].
  eapply intern_post; [|exact Invoke].
  intros u [At [Frame Step]]. split; [exact At|]. split; [exact Frame|].
  eapply intern_entry_post; [|exact Step].
  intros v [Ready [Saved [Kept Reader]]]. split; [exact Ready|].
  split; [exact Saved|]. split; [exact Kept|].
  eapply names_post_mono; [|exact Reader].
  intros w [Entered Read]. split; [exact Entered|].
  eapply (extend_first_find b G _ v w Q
    (checker_trampoline_layout d target base size ip pp sp input pins Call Size)
    Ready Entered); [| | |exact Read].
  - intros i I. exact (body_off_stack d target base size ip pp sp input pins _
      Call Size (AnonPlace i I)).
  - intros i value Cell.
    assert (I : (i < List.length (map B internNanonBytes))%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    exact (eq_trans (Kept _ (AnonPlace i I)) (AnonImage i value Cell)).
  - intros t' x Found FrameX. apply (NextProof t' x Found).
    intros q Out. rewrite (FrameX q (body_off_stack d target base size ip pp sp input pins q
      Call Size Out)). exact (Kept q Out).
Qed.

End X64DriverNanonFind.
Print Assumptions X64DriverNanonFind.checker_to_nanon_find.
