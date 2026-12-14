(** Compose future presize_tables steps with the matching pin path.
    A continuation receives the current physical entry state, the same
    loaded bytes that were present at driver entry, and the interpreter
    result at every caller depth. *)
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
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLCheckModeThree.
Import AguaLCheckModeThree.
From ConLeche Require Import X64CheckerDispatch X64CheckModeBytes X64CheckModeFrame
  X64CheckModeInput X64CheckModeRun AguaLCompileContext AguaLWFCalleeEntry
  AguaLTrampolineCaller AguaLPhysicalFrame AguaLStatementPost.
Import X64CheckerDispatch X64CheckModeBytes X64CheckModeFrame X64CheckModeInput
  X64CheckModeRun AguaLCompileContext AguaLWFCalleeEntry AguaLTrampolineCaller
  AguaLPhysicalFrame AguaLStatementPost.
Open Scope Z_scope.
Open Scope list_scope.

From ConLeche Require Import X64CheckModeEntry X64CheckACapBytes X64CheckACapRun
  X64CheckACapInput AguaLAbiRegionMemory AguaLProtectedMemory.
Import X64CheckModeEntry X64CheckACapBytes X64CheckACapRun X64CheckACapInput
  AguaLAbiRegionMemory AguaLProtectedMemory.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
From ConLeche Require Import X64DriverCapCall X64CapBodyBytes X64CapEpilogue
  X64CapELF X64CapReturn AguaLCheckLoadedCapacity AguaCheckerInlinedProgram.
Import X64DriverCapCall X64CapBodyBytes X64CapEpilogue X64CapELF X64CapReturn.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
From ConLeche Require Import X64DriverCapReturn X64CapGroupRun X64CheckAPinBytes
  X64PinFrame X64CheckAPinStart AguaLCheckLoadedPins AguaLPhysicalCallPush
  X64PinObservation.
Import X64DriverCapReturn X64CapGroupRun X64CheckAPinBytes X64PinFrame
  X64CheckAPinStart AguaLCheckLoadedPins AguaLPhysicalCallPush X64PinObservation.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
From ConLeche Require Import X64DriverPinStart X64PinLoopRun X64PinLoopExit
  X64PresizeBytes X64PresizeFrame X64PresizeFirst AguaCheckerInlinedData
  AguaLCheckLoadedPresize.
Import X64DriverPinStart X64PinLoopRun X64PinLoopExit
  X64PresizeBytes X64PresizeFrame X64PresizeFirst AguaLCheckLoadedPresize.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverPresize.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable initialHeap
  AguaCheckerInlinedFn0173 AguaCheckerInlinedFn0174 checkerGroups sequenceBytes
  guardRun tailRun prologueRun callRun checkModeRun capBodyBytes AguaCheckerInlinedProgram.

Local Opaque capRun bodyRun loopSteps AguaCheckerInlinedData0001 presizeRun
  presizeContinuation internContinuation.

Lemma pin_post b n (P Q : state -> Prop) s :
  (forall u, P u -> Q u) -> pinRun b n P s -> pinRun b n Q s.
Proof.
  intros Transfer. revert s. induction n as [|n IH]; intros s Path.
  - apply Transfer. exact Path.
  - cbn [pinRun] in Path |- *. eapply All_mono; [exact IH|exact Path].
Qed.
Local Opaque pinRun.

Lemma prefix_agrees pins rom extra j :
  pins = rom ++ extra -> (j < List.length rom)%nat -> ~ Mismatch pins rom j.
Proof.
  intros Equal Index [_ [x [y [Pin [Rom Ne]]]]]. subst pins.
  rewrite nth_error_app1, Rom in Pin by exact Index. injection Pin as E.
  apply Ne. now rewrite E.
Qed.

Definition ReachesPresize b d (K : state -> state -> Prop) :=
  guardRun b 24 (tailRun b (10901 + 3)%nat
    (prologueRun 12 (callRun b 3 (checkModeRun b 14
      (fun initial => capRun b 9 (bodyRun b 968
        (pinRun b 7 (pinRun b loopSteps (K initial)))) initial)))))
    (State d (imagePC b 0)).

Definition InternResult input pins initial :=
  forall k, checkResult input pins k =
    if 21375 <? Z.of_nat (Datatypes.S (Datatypes.S k)) then internContinuation input pins initial k
    else AguaL.Error AguaL.OutOfFuel.

Definition PresizePlacement b base size sp (image : list byte) :=
  forall i, (i < List.length image)%nat ->
    CodeOutside base size sp (offset (presizePC b) i).

Lemma presize_code_frame b d target base size ip pp sp input pins ready
    before final initial start returned s :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
    (called b d target) ready ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  let m := AguaL.setGlobal (initialHeap checkerTable input pins) 8 (W 3) in
  before = setupInput G 0 ready ->
  Entered G AguaCheckerInlinedFn0173 [] sp ready (imagePC b 55) m before ->
  Dispatched b G sp ready m before final ->
  AtCheckA b G sp ready m (machine final) initial ->
  AtCapCheck b G m (machine initial) start ->
  CapReturned (machine start) (afterCapCall b) returned ->
  PresizeEntry b G input pins (machine returned) s ->
  forall q, CodeOutside base size sp q -> dmem (machine s) q = dmem d q.
Proof.
  intros Call Size Mode G m Before Entry Dispatch At Cap Return Here q Outside.
  pose proof (body_off_stack d target base size ip pp sp input pins _ Call Size Outside) as Off.
  rewrite (pe_keep _ _ _ _ _ _ Here _ Off),
    (same_memory _ _ (returned_frame _ _ _ Return)).
  change (dmem (machine start) q = dmem d q).
  rewrite (cap_frame _ _ _ _ _ Cap _ Off).
  destruct (branch_execution b G sp ready m (machine final) initial At)
    as [_ _ _ _ _ _ Mem _ _]. rewrite Mem.
  exact (dispatch_code_frame b d target base size ip pp sp input pins ready
    AguaCheckerInlinedFn0173 m before final q Call Size Mode Before Entry
    (proj1 Dispatch) Outside).
Qed.

Theorem driver_presize_continuation b d target base size ip pp sp input pins extra image
    (K : state -> state -> Prop) :
  AbiCall base size ip pp sp input pins target d ->
  driverNeed <= Z.of_nat size ->
  Z.of_nat (List.length input) < halfModulus ->
  Z.of_nat (List.length pins) < halfModulus ->
  PinFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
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
  BytesAt (dmem d) (presizePC b) image -> PresizePlacement b base size sp image ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  (forall initial returned s, PresizeEntry b G input pins returned s ->
    BytesAt (dmem (machine s)) (presizePC b) image ->
    (forall q, CodeOutside base size sp q -> dmem (machine s) q = dmem d q) ->
    InternResult input pins initial -> K initial s) ->
  ReachesPresize b d K.
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Apart Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated G Continue.
  pose proof (checker_driver_through_pins b d target base size ip pp sp input pins Call Size
    Input Pins Fits Code Mode Guard Stores Placement Loaded Apart Image Outside CapBytes Place
    Body FitsBody PinBytes PinPlace) as Run.
  assert (Long : (Z.of_nat (List.length pins) <? 21375) = false).
  { rewrite Equal, List.length_app. pose proof pin_rom_size. apply Z.ltb_ge. lia. }
  unfold ReachesPresize.
  eapply guard_post; [|exact Run]. intros stores Tail.
  eapply tail_post; [|exact Tail]. intros entry [_ [Ready Enter]].
  eapply prologue_post; [|exact Enter]. intros before [_ [Setup [Entry Invoke]]].
  eapply call_post; [|exact Invoke]. intros final [Dispatch ToA].
  eapply mode_post; [|exact ToA]. intros initial [AtA CallCap].
  eapply cap_post; [|exact CallCap]. intros start [Cap [ReturnRun _]].
  eapply body_post; [|exact ReturnRun]. intros returned [Return GuardRun].
  unfold pinSteps in GuardRun. rewrite Long in GuardRun.
  eapply pin_post; [|exact GuardRun]. intros out Outcome.
  pose proof (proj2 (proj2 (proj2 (proj2 Outcome)))) as Observed.
  unfold PinObservation in Observed. cbn zeta in Observed. rewrite Long in Observed.
  destruct Observed as [_ [[more [_ [Loop Source]]]|[j [Index [Bad _]]]]].
  - eapply pin_post; [|exact Loop]. intros s Reached.
    pose proof (presize_entry_frame b G sp (machine entry) input pins (machine final)
      initial start returned out s (checker_trampoline_layout d target base size ip pp sp
        input pins Call Size) eq_refl AtA Cap Return Outcome Reached) as Here.
    pose proof (presize_code_frame b d target base size ip pp sp input pins (machine entry)
      (machine before) final initial start returned s Call Size Ready
      Setup Entry Dispatch AtA Cap Return Here) as Frame.
    apply (Continue initial (machine returned) s Here).
    + intros i v Cell.
      assert (I : (i < List.length image)%nat).
      { apply nth_error_Some. rewrite Cell. discriminate. }
      rewrite (Frame _ (Separated i I)). exact (Future i v Cell).
    + exact Frame.
    + intro k. rewrite Source, presize_continuation. reflexivity.
  - exact (False_rect _ (prefix_agrees pins _ extra j Equal Index Bad)).
Qed.

Theorem checker_first_amount b d target base size ip pp sp input pins extra :
  AbiCall base size ip pp sp input pins target d ->
  driverNeed <= Z.of_nat size ->
  Z.of_nat (List.length input) < halfModulus ->
  Z.of_nat (List.length pins) < halfModulus ->
  PresizeFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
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
  PresizeImage b (dmem d) -> PresizePlacement b base size sp (map B presizeBytes) ->
  ReachesPresize b d (fun initial s =>
    InternResult input pins initial /\
    presizeRun b 23 (AmountReady b input pins (machine s)) s).
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Apart Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated.
  assert (Enough : PinFits b).
  { destruct Fits. unfold PinFits. lia. }
  eapply (driver_presize_continuation b d target base size ip pp sp input pins extra
    (map B presizeBytes) _ Call Size Input Pins Enough Code Mode Guard Stores Placement
    Loaded Apart Image Outside CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated).
  intros initial returned s Here Bytes _ Source. split; [exact Source|].
  exact (first_amount_loaded b _ input pins returned s Here Bytes).
Qed.
End X64DriverPresize.
Print Assumptions X64DriverPresize.checker_first_amount.
