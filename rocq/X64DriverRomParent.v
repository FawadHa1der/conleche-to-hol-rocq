(** Compose the reader's first pair of unsigned guards with all 98
    previous numeric ticks. The same child witness supplies both the
    stack distance and all three saved words of the outer reader. *)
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
From ConLeche Require Import AguaLCheckLoadedChild X64InternEntrySteps X64FirstRomName X64RomNameDispatch
  X64DriverAnonymousReturn X64RomChildBytes X64RomChildFrame X64RomChildReturn.
Import AguaLCheckLoadedChild X64InternEntrySteps X64FirstRomName X64RomNameDispatch
  X64DriverAnonymousReturn X64RomChildBytes X64RomChildFrame X64RomChildReturn.
From ConLeche Require Import AguaLStatementPost AguaLPhysicalFrame
  X64DriverRomChild X64RomParentBytes X64RomParentFrame X64RomParentSteps.
Import AguaLStatementPost AguaLPhysicalFrame
  X64DriverRomChild X64RomParentBytes X64RomParentFrame X64RomParentSteps.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverRomParent.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable checkerGroups sequenceBytes
  AguaCheckerInlinedData0001 AguaCheckerInlinedProgram presized nanonPushed romNameRun internNanonRun nanonFindRun.


Definition ParentPlacement b base size sp :=
  forall i, ParentRange i -> CodeOutside base size sp (romNameOffset b i).

Lemma outer_bounds G d :
  Z.of_nat (stackHigh G) = Z.of_nat (stackLow G) + 1073741824 ->
  U (regs d RSP) - Z.of_nat (stackLow G) = 1073741544 ->
  FrameBounds G d 14.
Proof.
  intros Height Position. unfold FrameBounds, frameTop.
  pose proof (U_range (regs d RSP)). lia.
Qed.

Record NumericParent b G input pins w r t y bits v rest : Prop := {
  parent_steps : drive numericExecute 110 y bits = Some (v,rest);
  parent_boundary : exists u mid,
    NumericChild b G input pins w r t y bits u mid /\
    drive numericExecute 12 u mid = Some (v,rest);
  parent_result : ParentResult b G input pins (machine w) v;
  parent_address : U (pc v) = b + 2436684;
  parent_stack : U (regs (machine v) RSP) - Z.of_nat (stackLow G) = 1073741544
}.

Lemma finish_parent b G input pins extra w r t y bits u mid :
  LayoutOk G -> layoutTable G = checkerTable ->
  Z.of_nat (stackHigh G) = Z.of_nat (stackLow G) + 1073741824 ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  RomNameFits b -> ParentOffStack b G ->
  NumericChild b G input pins w r t y bits u mid -> ParentImage b (dmem (machine u)) ->
  exists v rest, NumericParent b G input pins w r t y bits v rest /\
    (forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine v) q = dmem (machine u) q).
Proof.
  intros Layout Table Height Match Fits Apart Child Image.
  pose proof (child_parent _ _ _ _ _ _ _ _ _ _ _ Child) as Call.
  pose proof (child_result _ _ _ _ _ _ _ _ _ _ _ Child) as Result.
  pose proof (child_stack _ _ _ _ _ _ _ _ _ _ _ Child) as Stack.
  destruct (check_parent b G input pins extra (machine w) r u Layout Table Match Apart
    (outer_bounds G (machine u) Height Stack) Call Result Image mid)
    as [v [rest [Last [Parent Keep]]]].
  exists v,rest. split; [|exact Keep]. constructor.
  - exact (drive_more numericExecute 98 12 y bits u mid v rest
      (child_steps _ _ _ _ _ _ _ _ _ _ _ Child) Last).
  - exists u,mid. exact (conj Child Last).
  - exact Parent.
  - rewrite (pr_pc _ _ _ _ _ _ Parent).
    rewrite (proj2 (rom_name_addresses b Fits) 209%nat ltac:(lia)). lia.
  - pose proof (pf_stack _ _ _ _ _ _ (pr_frame _ _ _ _ _ _ Parent)).
    pose proof (cr_unsigned _ _ _ _ _ _ Result).
    pose proof (tc_distance _ _ _ _ _ _ _ _ Call). lia.
Qed.

Definition ThroughParent b d G base size sp input pins (Q : state -> Prop) :=
  ThroughMiss b d G base size sp input pins (fun y =>
    forall bits, exists w r t v rest, NumericParent b G input pins w r t y bits v rest /\
      (forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q) /\ Q v).

Theorem checker_to_rom_parent b d target base size ip pp sp input pins extra :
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
  ChildTail b (dmem d) -> ChildTailPlacement b base size sp ->
  ParentImage b (dmem d) -> ParentPlacement b base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  forall Q : state -> Prop,
  (forall w r t y bits u rest, NumericParent b G input pins w r t y bits u rest ->
    (forall q, CodeOutside base size sp q -> dmem (machine u) q = dmem d q) -> Q u) ->
  ThroughParent b d G base size sp input pins Q.
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image OutsideMode
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next PlaceNext Entry
    EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace ProbeImage ProbePlace NewImage NewPlace
    Tail TailPlace Segment PlaceSegment G Q Continue.
  pose proof (checker_trampoline_layout d target base size ip pp sp input pins Call Size) as Layout.
  assert (Off : forall q, CodeOutside base size sp q -> ~ InStack G (Z.to_nat (U q))).
  { intros q Out. exact (body_off_stack d target base size ip pp sp input pins q Call Size Out). }
  assert (Apart : ParentOffStack b G).
  { intros i Range. exact (Off _ (PlaceSegment i Range)). }
  assert (Height : Z.of_nat (stackHigh G) = Z.of_nat (stackLow G) + 1073741824).
  { change (Z.of_nat (stackLow G + abiStack) = Z.of_nat (stackLow G) + 1073741824).
    rewrite Nat2Z.inj_add, abi_stack_value. reflexivity. }
  pose proof (checker_to_rom_child b d target base size ip pp sp input pins extra
    Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image OutsideMode
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next PlaceNext Entry
    EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace ProbeImage ProbePlace NewImage NewPlace
    Tail TailPlace (fun _ => True) (fun _ _ _ _ _ _ _ _ _ => I)) as Prefix.
  unfold ThroughChild in Prefix. unfold ThroughParent.
  eapply (map_miss b d G base size sp input pins); [|exact Prefix].
  intros w0 r0 t0 x y _ _ _ _ _ Children bits.
  destruct (Children bits) as [w [r [t [u [mid [Child [Saved _]]]]]]].
  assert (LoadedParent : ParentImage b (dmem (machine u))).
  { apply (parent_image_frame b _ _ Segment).
    intros i Range. exact (Saved _ (PlaceSegment i Range)). }
  destruct (finish_parent b G input pins extra w r t y bits u mid Layout eq_refl Height
    Equal (rom_name_fits b Fits) Apart Child LoadedParent) as [v [rest [Done Keep]]].
  assert (Kept : forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q).
  { intros q Out. exact (eq_trans (Keep q (Off q Out)) (Saved q Out)). }
  exists w,r,t,v,rest. exact (conj Done (conj Kept (Continue w r t y bits v rest Done Kept))).
Qed.

End X64DriverRomParent.
Print Assumptions
  X64RomParentBytes.parent_step
  X64RomParentFrame.recover_parent
  X64RomParentFrame.parent_store
  X64RomParentSteps.twelve_steps
  X64RomParentSteps.check_parent
  X64DriverRomParent.finish_parent
  X64DriverRomParent.checker_to_rom_parent.
