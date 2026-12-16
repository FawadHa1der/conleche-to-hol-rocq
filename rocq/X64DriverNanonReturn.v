(** From the ABI image to the RET of the first nanon_push. Preserve the
    existing prefix through the lookup miss, then consume a single stream
    for both numeric blocks. Only the reached push ranges and their usual
    placement are added to the hypotheses of checker_to_nanon_miss. *)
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
  AguaLTable AguaLTableFacts AguaLProtectedMemory
  X64NanonPushMemory X64NanonPushReads X64NanonPushHead X64NanonPushInsert.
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
  AguaLTable AguaLTableFacts AguaLProtectedMemory.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverNanonReturn.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable checkerGroups sequenceBytes
  AguaCheckerInlinedData0001 AguaCheckerInlinedProgram presized ThroughMiss nanonPushed.


Definition PushPlacement b base size sp :=
  forall i, PushRange i -> CodeOutside base size sp (pushPC b i).

Lemma outside_push d target base size ip pp sp input pins q :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  CodeOutside base size sp q ->
  Outside (abiLayout checkerTable base ip (List.length input) pp (List.length pins)) q.
Proof.
  intros Call Size Safe. split.
  - exact (body_off_stack d target base size ip pp sp input pins q Call Size Safe).
  - assert (Small : (abiNeed checkerTable <= size)%nat).
    { rewrite <- checker_entry_size in Size. apply Nat2Z.inj_le in Size.
      unfold drvNeed in Size. lia. }
    pose proof (abi_call_geometry checkerTable base size ip pp sp input pins
      target d Call Small) as Geometry.
    pose (G := abiLayout checkerTable base ip (List.length input) pp (List.length pins)).
    intros a Target Hit. apply (Safe (Z.to_nat (U q))).
    + left. eapply (presize_inside checkerTable base size ip (List.length input)
        pp (List.length pins) a (AguaLTable.len64 (layoutTable G) (AguaL.tier0 a))
        (base64 (layoutTable G) (AguaL.tier0 a)) (Z.to_nat (U q))
        checker_abi_table_valid Geometry); [|exact Hit].
      constructor; [exact (touched_dom G a eq_refl Target)|reflexivity|reflexivity].
    + symmetry. apply address_coordinate.
Qed.

Record NumericPush b G input pins origin y bits t rest : Prop := {
  total_steps : drive numericExecute 82 y bits = Some (t,rest);
  push_boundary : exists z more,
    drive numericExecute 14 y bits = Some (z,more) /\
    FirstPush b G input pins origin z /\
    drive numericExecute 68 z more = Some (t,rest) /\
    PushResult b G input pins z t
}.

Theorem miss_to_return b G input pins origin x y :
  LayoutOk G -> layoutTable G = checkerTable ->
  InternNanonFits b -> InternNanonOffStack b G ->
  AtFirstFind b G (presized input pins) origin x ->
  FirstMiss b G (presized input pins) x y ->
  PushImage b (dmem (machine y)) -> Placed b G ->
  forall bits, exists t rest, NumericPush b G input pins origin y bits t rest /\
    (forall q, Outside G q -> dmem (machine t) q = dmem (machine y) q).
Proof.
  intros Layout Table Fits Apart Find Miss Image Place bits.
  destruct (miss_to_push b G input pins origin x y Layout Table Fits Apart Find Miss bits)
    as [z [more [First [Entry Same]]]].
  assert (Code : PushImage b (dmem (machine z))).
  { apply (image_frame b _ _ Image).
    intros i Range. exact (Same _ (proj1 (Place i Range))). }
  destruct (run_push b G input pins origin z Layout Table Place Entry Code more)
    as [t [rest [Second Push]]].
  exists t, rest. split.
  - constructor.
    + exact (drive_more numericExecute 14 68 y bits z more t rest First Second).
    + exists z, more. exact (conj First (conj Entry (conj Second Push))).
  - intros q [Off Arrays].
    exact (eq_trans (out_keep _ _ _ _ _ _ (result_state _ _ _ _ _ _ Push)
      q (or_introl Off) Arrays) (Same q Off)).
Qed.

Definition ThroughPushReturn b d G base size sp input pins (Q : state -> Prop) :=
  ThroughMiss b d G base size sp input pins (fun y =>
    forall bits, exists t rest origin, NumericPush b G input pins origin y bits t rest /\
      (forall q, CodeOutside base size sp q -> dmem (machine t) q = dmem d q) /\ Q t).

Theorem checker_to_nanon_return b d target base size ip pp sp input pins extra :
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
  (forall origin y bits z rest, NumericPush b G input pins origin y bits z rest ->
    (forall q, CodeOutside base size sp q -> dmem (machine z) q = dmem d q) -> Q z) ->
  ThroughPushReturn b d G base size sp input pins Q.
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image OutsideMode
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next PlaceNext Entry
    EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace ProbeImage ProbePlace NewImage NewPlace G Q Continue.
  pose proof (checker_trampoline_layout d target base size ip pp sp input pins Call Size) as Layout.
  assert (Off : forall q, CodeOutside base size sp q -> ~ InStack G (Z.to_nat (U q))).
  { intros q Out. exact (body_off_stack d target base size ip pp sp input pins q Call Size Out). }
  assert (CallerApart : InternNanonOffStack b G).
  { intros i I. exact (Off _ (AnonPlace i I)). }
  unfold ThroughPushReturn.
  apply (checker_to_nanon_miss b d target base size ip pp sp input pins extra
    Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image OutsideMode
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next PlaceNext Entry
    EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace ProbeImage ProbePlace).
  intros t x y Find Returned Kept bits.
  assert (SafeCode : forall q, CodeOutside base size sp q -> Outside G q).
  { intros q Out. exact (outside_push d target base size ip pp sp input pins q Call Size Out). }
  assert (PlacePush : Placed b G).
  { intros i Range. exact (SafeCode _ (NewPlace i Range)). }
  assert (ImagePush : PushImage b (dmem (machine y))).
  { apply (image_frame b _ _ NewImage). intros i Range. exact (Kept _ (NewPlace i Range)). }
  destruct (miss_to_return b G input pins (machine t) x y Layout eq_refl
    (intern_nanon_fits b (rom_name_fits b Fits)) CallerApart Find Returned ImagePush PlacePush bits)
    as [z [rest [Run Same]]].
  assert (Frame : forall q, CodeOutside base size sp q -> dmem (machine z) q = dmem d q).
  { intros q Out. exact (eq_trans (Same q (SafeCode q Out)) (Kept q Out)). }
  exists z, rest, (machine t).
  exact (conj Run (conj Frame (Continue (machine t) y bits z rest Run Frame))).
Qed.

End X64DriverNanonReturn.

Print Assumptions
  X64NanonPushBytes.push_step
  X64NanonPushBytes.op_357
  X64NanonPushBytes.op_2892
  X64NanonPushMemory.cell_region
  X64NanonPushMemory.cell_memory
  X64NanonPushFrame.save
  X64NanonPushFrame.write
  X64NanonPushReads.counter_value
  X64NanonPushReads.slot_offset
  X64NanonPushReads.generation
  X64NanonPushHead.enter
  X64NanonPushHead.room
  X64NanonPushHead.record_store
  X64NanonPushInsert.entry_words
  X64NanonPushInsert.slot_first
  X64NanonPushInsert.slot_second
  X64NanonPushInsert.advance
  X64NanonPushReturn.no_growth
  X64NanonPushReturn.tail_return
  X64NanonPushRun.body
  X64NanonPushRun.run_push
  X64DriverNanonReturn.miss_to_return
  X64DriverNanonReturn.checker_to_nanon_return.
