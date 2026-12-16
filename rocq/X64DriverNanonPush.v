(** Resume after the first lookup RET. The 14 instructions from the
    return address through CALL use [drive numericExecute]. The earlier
    ABI path is the existing [ThroughMiss] proof. [push_source] checks
    the source call with these actual registers, leaving the execution
    of the native callee and its result relation to a later block. *)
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
  AguaCheckerInlinedData AguaCheckerInlinedProgram X64DriverNanonMiss
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric
  X64NanonPersistentCall AguaLCheckLoadedNanonPush.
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
  X64NanonPersistentCall AguaLCheckLoadedNanonPush.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverNanonPush.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable checkerGroups sequenceBytes
  AguaCheckerInlinedData0001 AguaCheckerInlinedProgram presized ThroughMiss nanonPushed.

Record FirstPush b G input pins origin z : Prop := {
  push_entry : AtNanonPush b G (presized input pins) (afterAnonCall b) origin z;
  push_address : U (pc z) = b + 2249832;
  push_stack : U (regs (machine z) RSP) - Z.of_nat (stackLow G) = 1073741360;
  push_source : forall k, AguaL.run AguaCheckerInlinedProgram (Datatypes.S k) "nanon_push"
    [regs (machine z) RDI; regs (machine z) R8] (presized input pins) =
    AguaL.Ok ([W 0],nanonPushed input pins)
}.

Lemma first_push b G input pins origin x z :
  InternNanonFits b -> AtFirstFind b G (presized input pins) origin x ->
  AtNanonPush b G (presized input pins) (afterAnonCall b) origin z ->
  FirstPush b G input pins origin z.
Proof.
  intros Fits [Find [Distance _]] Push. constructor.
  - exact Push.
  - rewrite (push_pc _ _ _ _ _ _ Push).
    exact (proj1 (proj2 (intern_nanon_addresses b Fits))).
  - rewrite (push_distance _ _ _ _ _ _ Push).
    rewrite (find_distance _ _ _ _ _ _ Find) in Distance. exact Distance.
  - intro k. rewrite (push_tier _ _ _ _ _ _ Push), (push_index _ _ _ _ _ _ Push).
    exact (run_nanon_push input pins k).
Qed.

Theorem miss_to_push b G input pins origin x y :
  LayoutOk G -> layoutTable G = checkerTable ->
  InternNanonFits b -> InternNanonOffStack b G ->
  AtFirstFind b G (presized input pins) origin x ->
  FirstMiss b G (presized input pins) x y ->
  forall bits, exists z rest, drive numericExecute 14 y bits = Some (z,rest) /\
    FirstPush b G input pins origin z /\
    (forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine z) q = dmem (machine y) q).
Proof.
  intros Layout Table Fits Apart Find Returned bits.
  pose proof (first_return _ _ _ _ _ Returned) as Miss.
  pose proof (first_locals _ _ _ _ _ Returned origin Find) as Locals.
  assert (Reached : resume 14 (AtNanonPush b G (presized input pins) (afterAnonCall b) origin) y).
  { pose proof (persistent_call b G input pins (afterAnonCall b) origin (machine y)
      Layout Table Apart Locals (first_fuel _ _ _ _ _ Returned)
      (miss_rax _ _ _ _ _ Miss) (miss_rdi _ _ _ _ _ Miss)
      (miss_r8 _ _ _ _ _ Miss) (miss_r9 _ _ _ _ _ Miss)) as Run.
    rewrite <- (miss_pc _ _ _ _ _ Miss) in Run. destruct y. exact Run. }
  destruct (runs _ _ _ Reached bits) as [z [rest [Run Push]]].
  exists z, rest. split; [exact Run|]. split.
  - exact (first_push b G input pins origin x z Fits Find Push).
  - intros q Safe.
    exact (eq_trans (push_keep _ _ _ _ _ _ Push q (or_introl Safe))
      (eq_sym (nn_keep _ _ _ _ _ (nl_frame _ _ _ _ _ _ Locals) q (or_introl Safe)))).
Qed.

Definition ThroughPush b d G base size sp input pins (Q : state -> Prop) :=
  ThroughMiss b d G base size sp input pins (fun y =>
    forall bits, exists z rest origin, drive numericExecute 14 y bits = Some (z,rest) /\
      FirstPush b G input pins origin z /\
      (forall q, CodeOutside base size sp q -> dmem (machine z) q = dmem d q) /\ Q z).

Theorem checker_to_nanon_push b d target base size ip pp sp input pins extra :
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
  (forall origin z, FirstPush b G input pins origin z ->
    (forall q, CodeOutside base size sp q -> dmem (machine z) q = dmem d q) -> Q z) ->
  ThroughPush b d G base size sp input pins Q.
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next Placed Entry
    EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace ProbeImage ProbePlace G Q Continue.
  pose proof (checker_trampoline_layout d target base size ip pp sp input pins Call Size) as Layout.
  assert (Off : forall q, CodeOutside base size sp q -> ~ InStack G (Z.to_nat (U q))).
  { intros q Out. exact (body_off_stack d target base size ip pp sp input pins q Call Size Out). }
  assert (CallerApart : InternNanonOffStack b G).
  { intros i I. exact (Off _ (AnonPlace i I)). }
  unfold ThroughPush.
  apply (checker_to_nanon_miss b d target base size ip pp sp input pins extra
    Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next Placed Entry
    EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace ProbeImage ProbePlace).
  intros t x y Find Returned Kept bits.
  destruct (miss_to_push b G input pins (machine t) x y Layout eq_refl
    (intern_nanon_fits b (rom_name_fits b Fits)) CallerApart Find Returned bits)
    as [z [rest [Run [Push Same]]]].
  assert (Frame : forall q, CodeOutside base size sp q -> dmem (machine z) q = dmem d q).
  { intros q Out. exact (eq_trans (Same q (Off q Out)) (Kept q Out)). }
  exists z, rest, (machine t).
  exact (conj Run (conj Push (conj Frame (Continue (machine t) z Push Frame)))).
Qed.

End X64DriverNanonPush.

Print Assumptions
  X64NanonResumeNumeric.runs
  X64NanonResumeNumeric.resume_step
  X64NanonResumeNumeric.decoded_269
  X64NanonPersistentCall.scratch_read
  X64NanonPersistentCall.persistent_call
  X64DriverNanonPush.miss_to_push
  X64DriverNanonPush.checker_to_nanon_push.
