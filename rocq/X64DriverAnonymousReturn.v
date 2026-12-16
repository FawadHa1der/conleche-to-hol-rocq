(** Compose the existing 82 ticks from the lookup miss with all six
    remaining instructions of intern_nanon. The ABI hypotheses are those
    used by checker_to_nanon_return, with no extra image or stack facts. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Abi
  X64DeclineUnified X64DriverModeBytes X64SetupGuardBytes X64SetupStoreBytes
  X64SetupStoreSequence X64SetupStoreDriver X64SetupTailBytes X64CheckerStoreImage
  X64CheckerTrampoline X64CheckerDispatch X64CheckModeBytes X64CheckModeFrame
  X64CheckModeEntry X64CheckACapBytes X64DriverCapCall X64CapELF X64DriverCapReturn
  X64CheckAPinBytes X64DriverPinStart X64PresizeBodyBytes X64PresizeState
  X64InternCallBytes X64DriverInternCall X64InternEntryBytes X64RomNamesBytes
  X64DriverRomNames X64RomNameBytes X64DriverAnonymous X64InternNanonBytes
  X64InternNanonHead X64DriverNanonFind X64NanonFindBytes X64NanonFindHead
  X64NanonFindMiss AguaL AguaLPhysicalLayout AguaLStackOwnership AguaLAbiLayout
  AguaLAbiCall AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind AguaCheckerTable AguaCheckerAbi
  AguaCheckerInlinedData AguaCheckerInlinedProgram X64DriverNanonMiss
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric
  X64NanonPersistentCall AguaLCheckLoadedNanonPush X64DriverNanonPush
  X64MainMoves X64CheckerSetup X64PresizeMemory X64PresizeReads
  X64NanonPushBytes X64NanonPushFrame X64NanonPushReturn X64NanonPushRun
  AguaLTable AguaLTableFacts AguaLProtectedMemory X64DriverNanonReturn
  X64NanonEpilogueFrame X64NanonEpilogue.
Import ListNotations X64Words X64 X64Memory X64Abi
  X64DeclineUnified X64DriverModeBytes X64SetupGuardBytes X64SetupStoreBytes
  X64SetupStoreSequence X64SetupStoreDriver X64SetupTailBytes X64CheckerStoreImage
  X64CheckerTrampoline X64CheckerDispatch X64CheckModeBytes X64CheckModeFrame
  X64CheckModeEntry X64CheckACapBytes X64DriverCapCall X64CapELF X64DriverCapReturn
  X64CheckAPinBytes X64DriverPinStart X64PresizeBodyBytes X64PresizeState
  X64InternCallBytes X64DriverInternCall X64InternEntryBytes X64RomNamesBytes
  X64DriverRomNames X64RomNameBytes X64DriverAnonymous X64InternNanonBytes
  X64InternNanonHead X64DriverNanonFind X64NanonFindBytes X64NanonFindHead
  X64NanonFindMiss AguaLPhysicalLayout AguaLStackOwnership AguaLAbiLayout
  AguaLAbiCall AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind X64DriverNanonMiss
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric
  X64NanonPersistentCall AguaLCheckLoadedNanonPush X64DriverNanonPush
  X64MainMoves X64CheckerSetup X64PresizeMemory X64PresizeReads
  X64NanonPushBytes X64NanonPushFrame X64NanonPushReturn X64NanonPushRun
  AguaLTable AguaLTableFacts AguaLProtectedMemory X64DriverNanonReturn
  X64NanonEpilogueFrame X64NanonEpilogue.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverAnonymousReturn.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable checkerGroups sequenceBytes
  AguaCheckerInlinedData0001 AguaCheckerInlinedProgram presized ThroughMiss nanonPushed.


Record NumericAnonymous b G input pins origin y bits s rest : Prop := {
  anon_steps : drive numericExecute 88 y bits = Some (s,rest);
  anon_boundary : exists t mid,
    NumericPush b G input pins origin y bits t mid /\
    drive numericExecute 6 t mid = Some (s,rest);
  anon_result : AnonymousReturn b G input pins origin s;
  anon_address : U (pc s) = b + 2436554;
  anon_stack : U (regs (machine s) RSP) - Z.of_nat (stackLow G) = 1073741424
}.

Theorem finish_push b G input pins origin y bits t mid :
  LayoutOk G -> layoutTable G = checkerTable -> RomNameFits b -> InternPlaced b G ->
  NumericPush b G input pins origin y bits t mid ->
  exists s rest, NumericAnonymous b G input pins origin y bits s rest /\
    (forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine s) q = dmem (machine t) q).
Proof.
  intros Layout Table Fits Placement Push.
  destruct (push_boundary _ _ _ _ _ _ _ _ _ Push) as [z [more [First [Entry [Call Result]]]]].
  destruct (push_to_anonymous b G input pins origin z t Layout Table Placement Entry Result mid)
    as [s [rest [Steps [Returned Keep]]]].
  exists s, rest. split; [|exact Keep]. constructor.
  - exact (drive_more numericExecute 82 6 y bits t mid s rest
      (total_steps _ _ _ _ _ _ _ _ _ Push) Steps).
  - exists t, mid. exact (conj Push Steps).
  - exact Returned.
  - rewrite (anon_pc _ _ _ _ _ _ Returned). unfold afterAnonCall.
    rewrite (proj2 (rom_name_addresses b Fits) 79%nat ltac:(lia)). lia.
  - pose proof (push_distance _ _ _ _ _ _ (push_entry _ _ _ _ _ _ Entry)) as Distance.
    pose proof (push_stack _ _ _ _ _ _ Entry) as Stack.
    rewrite (anon_unsigned _ _ _ _ _ _ Returned). lia.
Qed.

Definition ThroughAnonymousReturn b d G base size sp input pins (Q : state -> Prop) :=
  ThroughMiss b d G base size sp input pins (fun y =>
    forall bits, exists s rest origin, NumericAnonymous b G input pins origin y bits s rest /\
      (forall q, CodeOutside base size sp q -> dmem (machine s) q = dmem d q) /\ Q s).

Theorem checker_to_anonymous_return b d target base size ip pp sp input pins extra :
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
  NanonFindImage b (dmem d) -> NanonFindPlacement b base size sp ->
  PushImage b (dmem d) -> PushPlacement b base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  forall Q : state -> Prop,
  (forall origin y bits z rest, NumericAnonymous b G input pins origin y bits z rest ->
    (forall q, CodeOutside base size sp q -> dmem (machine z) q = dmem d q) -> Q z) ->
  ThroughAnonymousReturn b d G base size sp input pins Q.
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image OutsideMode
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next PlaceNext Entry
    EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace ProbeImage ProbePlace NewImage NewPlace G Q Continue.
  pose proof (checker_trampoline_layout d target base size ip pp sp input pins Call Size) as Layout.
  assert (Off : forall q, CodeOutside base size sp q -> ~ InStack G (Z.to_nat (U q))).
  { intros q Out. exact (body_off_stack d target base size ip pp sp input pins q Call Size Out). }
  assert (CallerApart : InternNanonOffStack b G).
  { intros i I. exact (Off _ (AnonPlace i I)). }
  unfold ThroughAnonymousReturn.
  apply (checker_to_nanon_miss b d target base size ip pp sp input pins extra
    Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image OutsideMode
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next PlaceNext Entry
    EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace ProbeImage ProbePlace).
  intros t x y Find Returned Kept bits.
  assert (SafeCode : forall q, CodeOutside base size sp q -> Outside G q).
  { intros q Out. exact (outside_push d target base size ip pp sp input pins q Call Size Out). }
  assert (CallerCode : InternPlaced b G).
  { intros i I. exact (SafeCode _ (AnonPlace i I)). }
  assert (PlacePush : Placed b G).
  { intros i Range. exact (SafeCode _ (NewPlace i Range)). }
  assert (ImagePush : PushImage b (dmem (machine y))).
  { apply (image_frame b _ _ NewImage). intros i Range. exact (Kept _ (NewPlace i Range)). }
  destruct (miss_to_return b G input pins (machine t) x y Layout eq_refl
    (intern_nanon_fits b (rom_name_fits b Fits)) CallerApart Find Returned ImagePush PlacePush bits)
    as [z [mid [Run Same]]].
  destruct (finish_push b G input pins (machine t) y bits z mid Layout eq_refl
    (rom_name_fits b Fits) CallerCode Run) as [s [rest [Done88 Saved]]].
  assert (Frame : forall q, CodeOutside base size sp q -> dmem (machine s) q = dmem d q).
  { intros q Out. exact (eq_trans (Saved q (Off q Out))
      (eq_trans (Same q (SafeCode q Out)) (Kept q Out))). }
  exists s, rest, (machine t).
  exact (conj Done88 (conj Frame (Continue (machine t) y bits s rest Done88 Frame))).
Qed.

End X64DriverAnonymousReturn.

Print Assumptions
  X64NanonEpilogueFrame.restored_slot
  X64NanonEpilogueFrame.recover
  X64NanonEpilogueFrame.spill_result
  X64NanonEpilogue.six_steps
  X64NanonEpilogue.push_to_anonymous
  X64DriverAnonymousReturn.finish_push
  X64DriverAnonymousReturn.checker_to_anonymous_return.
