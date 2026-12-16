(** Recover the matching pair of reader frames in the quantified
    driver prefix. This connects the actual interner origin, stack cursor
    and saved PC to the same nested CALL and to the 98-tick suffix. *)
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
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverRomChild.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable checkerGroups sequenceBytes
  AguaCheckerInlinedData0001 AguaCheckerInlinedProgram presized nanonPushed romNameRun internNanonRun nanonFindRun.


Lemma map_miss b d G base size sp input pins (P Q : state -> Prop) :
  (forall w r t x y,
    AtTagCall b G (presized input pins) (W 0) (afterRomNameCall b) (B 1) (machine w) r ->
    Recursion b G input pins r t ->
    AtFirstFind b G (presized input pins) (machine t) x ->
    FirstMiss b G (presized input pins) x y ->
    (forall q, CodeOutside base size sp q -> dmem (machine y) q = dmem d q) ->
    P y -> Q y) ->
  ThroughMiss b d G base size sp input pins P ->
  ThroughMiss b d G base size sp input pins Q.
Proof.
  unfold ThroughMiss,ThroughFind. intros Next Run.
  eapply reaches_post; [|exact Run].
  intros initial s [Source [Traversal BodyRun]]. split; [exact Source|].
  split; [exact Traversal|].
  eapply total_post; [|exact BodyRun].
  intros start [Post Invoke]. split; [exact Post|].
  eapply intern_post; [|exact Invoke].
  intros u [At [Frame Step]]. split; [exact At|]. split; [exact Frame|].
  eapply intern_entry_post; [|exact Step].
  intros v [Ready [Saved [Kept Reader]]]. split; [exact Ready|].
  split; [exact Saved|]. split; [exact Kept|].
  eapply names_post_mono; [|exact Reader].
  intros w [Entered Read]. split; [exact Entered|].
  unfold ToFirstFind in Read |- *. eapply rom_name_post; [|exact Read].
  intros t [r [Parent [Anon Find]]]. exists r. split; [exact Parent|]. split; [exact Anon|].
  eapply intern_nanon_post; [|exact Find]. intros x [AtX Lookup]. split; [exact AtX|].
  eapply nanon_find_post_map; [|exact Lookup]. intros y [Miss [Same Result]].
  exact (conj Miss (conj Same (Next w r t x y Parent Anon AtX Miss Same Result))).
Qed.

Definition ChildTailPlacement b base size sp :=
  forall i, (948 <= i < 953)%nat -> CodeOutside base size sp (romNameOffset b i).

Record NumericChild b G input pins w r t y bits u rest : Prop := {
  child_steps : drive numericExecute 98 y bits = Some (u,rest);
  child_parent : AtTagCall b G (presized input pins) (W 0) (afterRomNameCall b) (B 1) (machine w) r;
  child_call : Recursion b G input pins r t;
  child_boundary : exists s mid,
    NumericAnonymous b G input pins (machine t) y bits s mid /\
    drive numericExecute 10 s mid = Some (u,rest);
  child_result : ChildResult b G input pins r u;
  child_address : U (pc u) = b + 2436623;
  child_stack : U (regs (machine u) RSP) - Z.of_nat (stackLow G) = 1073741544
}.

Definition ThroughChild b d G base size sp input pins (Q : state -> Prop) :=
  ThroughMiss b d G base size sp input pins (fun y =>
    forall bits, exists w r t u rest, NumericChild b G input pins w r t y bits u rest /\
      (forall q, CodeOutside base size sp q -> dmem (machine u) q = dmem d q) /\ Q u).

Theorem checker_to_rom_child b d target base size ip pp sp input pins extra :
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
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  forall Q : state -> Prop,
  (forall w r t y bits u rest, NumericChild b G input pins w r t y bits u rest ->
    (forall q, CodeOutside base size sp q -> dmem (machine u) q = dmem d q) -> Q u) ->
  ThroughChild b d G base size sp input pins Q.
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image OutsideMode
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next PlaceNext Entry
    EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace ProbeImage ProbePlace NewImage NewPlace
    Tail TailPlace G Q Continue.
  pose proof (checker_trampoline_layout d target base size ip pp sp input pins Call Size) as Layout.
  assert (Off : forall q, CodeOutside base size sp q -> ~ InStack G (Z.to_nat (U q))).
  { intros q Out. exact (body_off_stack d target base size ip pp sp input pins q Call Size Out). }
  assert (CallerApart : InternNanonOffStack b G).
  { intros i I. exact (Off _ (AnonPlace i I)). }
  unfold ThroughChild. eapply (map_miss b d G base size sp input pins (fun _ => True));
    [|exact (checker_to_nanon_miss b d target base size ip pp sp input pins extra
    Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image OutsideMode
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next PlaceNext Entry
    EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace ProbeImage ProbePlace
    (fun _ => True) (fun _ _ _ _ _ _ => I))].
  intros w r t x y Parent Anon Find Returned Kept _ bits.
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
    (rom_name_fits b Fits) CallerCode Run) as [s [mid88 [Done88 Saved]]].
  assert (Frame : forall q, CodeOutside base size sp q -> dmem (machine s) q = dmem d q).
  { intros q Out. exact (eq_trans (Saved q (Off q Out))
      (eq_trans (Same q (SafeCode q Out)) (Kept q Out))). }
  assert (PlaceChild : forall i, ChildRange i -> CodeOutside base size sp (romNameOffset b i)).
  { intros i [Front|Back]; [exact (Safe i Front)|exact (TailPlace i Back)]. }
  assert (ChildCode : ChildImage b (dmem (machine s))).
  { apply (child_image_frame b _ _ (conj Bytes Tail)).
    intros i Range. exact (Frame _ (PlaceChild i Range)). }
  assert (Apart : ChildOffStack b G).
  { intros i Range. exact (Off _ (PlaceChild i Range)). }
  pose proof (anon_result _ _ _ _ _ _ _ _ _ Done88) as Interner.
  destruct (return_to_parent b G input pins extra r t s Layout eq_refl Apart Equal
    (tc_bounds _ _ _ _ _ _ _ _ Parent) Anon Interner ChildCode mid88)
    as [u [rest [Last [Result Same10]]]].
  assert (Done : NumericChild b G input pins w r t y bits u rest).
  { constructor.
    - exact (drive_more numericExecute 88 10 y bits s mid88 u rest
        (anon_steps _ _ _ _ _ _ _ _ _ Done88) Last).
    - exact Parent.
    - exact Anon.
    - exists s, mid88. exact (conj Done88 Last).
    - exact Result.
    - rewrite (cr_pc _ _ _ _ _ _ Result). unfold afterParentCall.
      rewrite (proj2 (rom_name_addresses b (rom_name_fits b Fits)) 148%nat ltac:(lia)). lia.
    - pose proof (tc_distance _ _ _ _ _ _ _ _ Anon) as Dist.
      pose proof (anon_unsigned _ _ _ _ _ _ Interner) as SP.
      pose proof (anon_stack _ _ _ _ _ _ _ _ _ Done88) as Stack.
      rewrite (cr_unsigned _ _ _ _ _ _ Result). lia. }
  assert (Kept10 : forall q, CodeOutside base size sp q -> dmem (machine u) q = dmem d q).
  { intros q Out. exact (eq_trans (Same10 q (Off q Out)) (Frame q Out)). }
  exists w,r,t,u,rest. exact (conj Done (conj Kept10 (Continue w r t y bits u rest Done Kept10))).
Qed.

End X64DriverRomChild.
Print Assumptions
  AguaLCheckLoadedChild.child_inlined
  AguaLCheckLoadedChild.child_original
  X64RomChildBytes.child_step
  X64RomChildFrame.child_spill
  X64RomChildReturn.ten_steps
  X64RomChildReturn.return_to_parent
  X64DriverRomChild.checker_to_rom_child.
