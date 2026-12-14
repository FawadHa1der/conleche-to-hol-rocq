(** Continue the ABI path into nanon_find and back to the suspended
    interner. The source arguments and results are read from the two
    machine states at the call boundary. The callee's private stack
    writes need not preserve unused bytes below the caller's frame. *)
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
  AguaLAbiCall AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind AguaCheckerTable
  AguaCheckerInlinedData AguaCheckerInlinedProgram.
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
  AguaLAbiCall AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverNanonMiss.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable checkerGroups sequenceBytes
  AguaCheckerInlinedData0001 AguaCheckerInlinedProgram presized ThroughFind nanonFindRun.

Definition NanonFindPlacement b base size sp :=
  forall i, (i < 351)%nat -> CodeOutside base size sp (nanonFindOffset b i).

Definition FindCorrespondence m x y :=
  forall k, AguaL.run AguaCheckerInlinedProgram (Datatypes.S k) "nanon_find"
    [regs (machine x) RDI; regs (machine x) R8] m =
    AguaL.Ok ([regs (machine y) RAX; regs (machine y) RDI;
               regs (machine y) R8; regs (machine y) R9], m).

Record FirstMiss b G m x y : Prop := {
  first_return : NanonMiss b G m (machine x) y;
  first_locals : forall origin, AtFirstFind b G m origin x ->
    NanonLocals b G m (afterAnonCall b) origin (machine y);
  first_stack : U (regs (machine y) RSP) - Z.of_nat (stackLow G) = 1073741368;
  first_fuel : U (regs (machine y) R14) = 4611686018427366517;
  first_image : NanonFindImage b (dmem (machine y));
  first_source : FindCorrespondence m x y
}.

Lemma find_correspondence b G input pins origin x y :
  AtFirstFind b G (presized input pins) origin x ->
  NanonMiss b G (presized input pins) (machine x) y ->
  FindCorrespondence (presized input pins) x y.
Proof.
  intros [Find _] Miss k.
  rewrite (find_tier _ _ _ _ _ _ Find), (find_hash _ _ _ _ _ _ Find),
    (miss_rax _ _ _ _ _ Miss), (miss_rdi _ _ _ _ _ Miss),
    (miss_r8 _ _ _ _ _ Miss), (miss_r9 _ _ _ _ _ Miss).
  exact (run_nanon_find input pins k).
Qed.

Lemma first_miss b G input pins origin x y :
  LayoutOk G -> InternNanonOffStack b G -> NanonFindOffStack b G ->
  AtFirstFind b G (presized input pins) origin x ->
  NanonFindImage b (dmem (machine x)) ->
  NanonMiss b G (presized input pins) (machine x) y ->
  FirstMiss b G (presized input pins) x y.
Proof.
  intros Layout CallerApart Apart At Image Miss.
  assert (Saved : forall o, AtFirstFind b G (presized input pins) o x ->
    NanonLocals b G (presized input pins) (afterAnonCall b) o (machine y)).
  { intros o [Entry _].
    exact (nanon_miss_locals b G (presized input pins) (afterAnonCall b) o x y
      Layout CallerApart Entry Miss). }
  constructor.
  - exact Miss.
  - exact Saved.
  - pose proof (nl_frame _ _ _ _ _ _ (Saved origin At)) as Frame.
    pose proof (find_distance _ _ _ _ _ _ (proj1 At)) as Distance.
    pose proof (proj1 (proj2 At)) as Start.
    rewrite (nn_sp _ _ _ _ _ Frame), subtract_small by lia. lia.
  - rewrite (miss_fuel _ _ _ _ _ Miss). exact (proj2 (proj2 At)).
  - intros i v Cell.
    assert (I : (i < List.length (map B nanonFindBytes))%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    exact (eq_trans (miss_keep _ _ _ _ _ Miss _ (or_introl (Apart i I))) (Image i v Cell)).
  - exact (find_correspondence b G input pins origin x y At Miss).
Qed.

Definition ThroughMiss b d G base size sp input pins (Q : state -> Prop) :=
  ThroughFind b d G base size sp input pins (fun x =>
    nanonFindRun b 42 (fun y => FirstMiss b G (presized input pins) x y /\
      (forall q, CodeOutside base size sp q -> dmem (machine y) q = dmem d q) /\ Q y) x).

Theorem checker_to_nanon_miss b d target base size ip pp sp input pins extra :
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
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  forall Q : state -> Prop,
  (forall t x y, AtFirstFind b G (presized input pins) (machine t) x ->
    FirstMiss b G (presized input pins) x y ->
    (forall q, CodeOutside base size sp q -> dmem (machine y) q = dmem d q) -> Q y) ->
  ThroughMiss b d G base size sp input pins Q.
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next Placed Entry
    EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace ProbeImage ProbePlace G Q Continue.
  pose proof (checker_trampoline_layout d target base size ip pp sp input pins Call Size) as Layout.
  assert (Off : forall q, CodeOutside base size sp q -> ~ InStack G (Z.to_nat (U q))).
  { intros q Out. exact (body_off_stack d target base size ip pp sp input pins q Call Size Out). }
  assert (CallerApart : InternNanonOffStack b G).
  { intros i I. exact (Off _ (AnonPlace i I)). }
  assert (Apart : NanonFindOffStack b G).
  { intros i I. exact (Off _ (ProbePlace i I)). }
  unfold ThroughMiss.
  apply (checker_to_nanon_find b d target base size ip pp sp input pins extra
    Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next Placed Entry
    EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace).
  intros t x At Kept.
  assert (Probe : NanonFindImage b (dmem (machine x))).
  { intros i v Cell.
    assert (I : (i < List.length (map B nanonFindBytes))%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    exact (eq_trans (Kept _ (ProbePlace i I)) (ProbeImage i v Cell)). }
  eapply nanon_find_post_map; [|exact (nanon_find_miss b G input pins (afterAnonCall b)
    (machine t) x Layout eq_refl (proj1 At) Probe Apart)].
  intros y Miss.
  pose proof (first_miss b G input pins (machine t) x y Layout CallerApart Apart
    At Probe Miss) as Returned.
  assert (Frame : forall q, CodeOutside base size sp q -> dmem (machine y) q = dmem d q).
  { intros q Out. rewrite (miss_keep _ _ _ _ _ Miss q (or_introl (Off q Out))).
    exact (Kept q Out). }
  exact (conj Returned (conj Frame (Continue t x y At Returned Frame))).
Qed.

End X64DriverNanonMiss.
Print Assumptions X64DriverNanonMiss.find_correspondence.
Print Assumptions X64DriverNanonMiss.checker_to_nanon_miss.
