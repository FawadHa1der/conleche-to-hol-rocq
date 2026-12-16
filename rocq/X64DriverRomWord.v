(** Complete the first 64-bit pin read and tag dispatch after the
    recursive reader returns. The same numeric trace reaches both
    the old boundary and the new one. *)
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
From ConLeche Require Import X64DriverRomParent X64RomWordBytes X64RomWordLoad X64RomWordSteps.
Import X64DriverRomParent X64RomWordBytes X64RomWordLoad X64RomWordSteps.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverRomWord.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable checkerGroups sequenceBytes
  AguaCheckerInlinedData0001 AguaCheckerInlinedProgram presized nanonPushed romNameRun internNanonRun nanonFindRun.


Definition WordPlacement b base size sp :=
  forall i, WordRange i -> CodeOutside base size sp (romNameOffset b i).

Record NumericWord b G input pins w r t y bits v rest : Prop := {
  word_steps : drive numericExecute 124 y bits = Some (v,rest);
  word_boundary : exists u mid,
    NumericParent b G input pins w r t y bits u mid /\
    drive numericExecute 14 u mid = Some (v,rest);
  word_result : WordResult b G input pins (machine w) v;
  word_address_pc : U (pc v) = b + 2436754;
  word_stack : U (regs (machine v) RSP) - Z.of_nat (stackLow G) = 1073741544
}.

Lemma finish_word b G input pins extra w r t y bits u mid :
  LayoutOk G -> layoutTable G = checkerTable ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  RomNameFits b -> ParentOffStack b G -> WordOffStack b G ->
  NumericParent b G input pins w r t y bits u mid -> WordImage b (dmem (machine u)) ->
  exists v rest, NumericWord b G input pins w r t y bits v rest /\
    (forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine v) q = dmem (machine u) q).
Proof.
  intros Layout Table Match Fits OldApart Apart Parent Image.
  destruct (read_word b G input pins extra (machine w) u Layout Table Match OldApart Apart
    (parent_result _ _ _ _ _ _ _ _ _ _ _ Parent) Image mid)
    as [v [rest [Last [Word [SP Keep]]]]].
  exists v,rest. split; [|exact Keep]. constructor.
  - exact (drive_more numericExecute 110 14 y bits u mid v rest
      (parent_steps _ _ _ _ _ _ _ _ _ _ _ Parent) Last).
  - exists u,mid. exact (conj Parent Last).
  - exact Word.
  - rewrite (wr_pc _ _ _ _ _ _ Word).
    rewrite (proj2 (rom_name_addresses b Fits) 279%nat ltac:(lia)). lia.
  - rewrite SP. exact (parent_stack _ _ _ _ _ _ _ _ _ _ _ Parent).
Qed.

Definition ThroughWord b d G base size sp input pins (Q : state -> Prop) :=
  ThroughMiss b d G base size sp input pins (fun y =>
    forall bits, exists w r t v rest, NumericWord b G input pins w r t y bits v rest /\
      (forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q) /\ Q v).

Theorem checker_to_rom_word b d target base size ip pp sp input pins extra :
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
  WordImage b (dmem d) -> WordPlacement b base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  forall Q : state -> Prop,
  (forall w r t y bits u rest, NumericWord b G input pins w r t y bits u rest ->
    (forall q, CodeOutside base size sp q -> dmem (machine u) q = dmem d q) -> Q u) ->
  ThroughWord b d G base size sp input pins Q.
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image OutsideMode
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next PlaceNext Entry
    EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace ProbeImage ProbePlace NewImage NewPlace
    Tail TailPlace Segment PlaceSegment WordCode WordPlace G Q Continue.
  pose proof (checker_trampoline_layout d target base size ip pp sp input pins Call Size) as Layout.
  assert (Off : forall q, CodeOutside base size sp q -> ~ InStack G (Z.to_nat (U q))).
  { intros q Out. exact (body_off_stack d target base size ip pp sp input pins q Call Size Out). }
  assert (OldApart : ParentOffStack b G).
  { intros i Range. exact (Off _ (PlaceSegment i Range)). }
  assert (Apart : WordOffStack b G).
  { intros i Range. exact (Off _ (WordPlace i Range)). }
  pose proof (checker_to_rom_parent b d target base size ip pp sp input pins extra
    Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image OutsideMode
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next PlaceNext Entry
    EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace ProbeImage ProbePlace NewImage NewPlace
    Tail TailPlace Segment PlaceSegment (fun _ => True) (fun _ _ _ _ _ _ _ _ _ => I)) as Prefix.
  unfold ThroughParent in Prefix. unfold ThroughWord.
  eapply (map_miss b d G base size sp input pins); [|exact Prefix].
  intros w0 r0 t0 x y _ _ _ _ _ Parents bits.
  destruct (Parents bits) as [w [r [t [u [mid [Parent [Saved _]]]]]]].
  assert (LoadedWord : WordImage b (dmem (machine u))).
  { apply (word_image_frame b _ _ WordCode).
    intros i Range. exact (Saved _ (WordPlace i Range)). }
  destruct (finish_word b G input pins extra w r t y bits u mid Layout eq_refl
    Equal (rom_name_fits b Fits) OldApart Apart Parent LoadedWord) as [v [rest [Done Keep]]].
  assert (Kept : forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q).
  { intros q Out. exact (eq_trans (Keep q (Off q Out)) (Saved q Out)). }
  exists w,r,t,v,rest. exact (conj Done (conj Kept (Continue w r t y bits v rest Done Kept))).
Qed.

End X64DriverRomWord.
Print Assumptions
  X64RomWordBytes.word_step
  X64RomWordLoad.source_word
  X64RomWordLoad.physical_word
  X64RomWordLoad.word_checks
  X64RomWordLoad.load_steps
  X64RomWordSteps.spill_steps
  X64RomWordSteps.read_word
  X64DriverRomWord.finish_word
  X64DriverRomWord.checker_to_rom_word.
