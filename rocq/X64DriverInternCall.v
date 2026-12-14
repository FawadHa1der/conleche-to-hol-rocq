(** Return from presize, store its result into check_a local 2,
    debit one unit of fuel and call the next function. The 20
    instruction bytes are supplied at the original driver entry. *)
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
From ConLeche Require Import X64DriverPresize X64PresizeBodyBytes
  X64PresizeState X64PresizeRun.
Import X64DriverPresize X64PresizeBodyBytes X64PresizeState X64PresizeRun.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
From ConLeche Require Import X64DriverPresizeReturn X64InternCallBytes AguaLCheckLoadedIntern.
Import X64DriverPresizeReturn X64InternCallBytes AguaLCheckLoadedIntern.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverInternCall.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable initialHeap
  checkerGroups sequenceBytes AguaCheckerInlinedData0001 fullPresizeBytes
  presizeSteps AguaCheckerInlinedProgram AguaLCheckLoadedCapacity.loaded
  guardRun tailRun prologueRun callRun checkModeRun capRun bodyRun pinRun loopSteps
  internRun internContinuation nameContinuation.

Lemma reaches_post b d (P Q : state -> state -> Prop) :
  (forall initial s, P initial s -> Q initial s) ->
  ReachesPresize b d P -> ReachesPresize b d Q.
Proof.
  intros Next Run. unfold ReachesPresize in Run |- *.
  eapply guard_post; [|exact Run]. intros stores Tail.
  eapply tail_post; [|exact Tail]. intros entry Enter.
  eapply prologue_post; [|exact Enter]. intros before Invoke.
  eapply call_post; [|exact Invoke]. intros final ToA.
  eapply mode_post; [|exact ToA]. intros initial CallCap.
  eapply cap_post; [|exact CallCap]. intros start ReturnRun.
  eapply body_post; [|exact ReturnRun]. intros returned GuardRun.
  eapply pin_post; [|exact GuardRun]. intros out Loop.
  exact (pin_post b loopSteps (P initial) (Q initial) out (Next initial) Loop).
Qed.

Lemma total_post b n (P Q : state -> Prop) s :
  (forall t, P t -> Q t) -> totalRun b n P s -> totalRun b n Q s.
Proof.
  intros Next. revert s. induction n as [|n IH]; intros s Run.
  - apply Next. exact Run.
  - cbn [totalRun] in Run |- *. eapply All_mono; [exact IH|exact Run].
Qed.
Local Opaque totalRun.

Lemma restored_bounds G origin d :
  LayoutOk G -> Z.of_nat (stackHigh G) = Z.of_nat (stackLow G) + 1073741824 ->
  U (regs origin RSP) - Z.of_nat (stackLow G) = 1073741752 ->
  regs d RSP = add (regs origin RSP) (W 8) ->
  FrameBounds G d 7 /\ CallRoom G d.
Proof.
  intros Layout Size Distance Restored.
  pose proof (@layout_stack_end G Layout) as End.
  assert (SP : U (regs d RSP) = U (regs origin RSP) + 8).
  { rewrite Restored, add_unsigned. change (U (W 8)) with 8.
    rewrite Z.mod_small; lia. }
  unfold FrameBounds, frameTop, CallRoom. rewrite SP. lia.
Qed.

Definition InternPlacement b base size sp :=
  forall i, (i < 20)%nat -> CodeOutside base size sp (internOffset b i).

Lemma after_return b d target base size ip pp sp input pins origin s :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  InternImage b (dmem d) -> InternPlacement b base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  (forall q, CodeOutside base size sp q -> dmem origin q = dmem d q) ->
  U (regs origin RSP) - Z.of_nat (stackLow G) = 1073741752 ->
  U (regs origin R14) = 4611686018427366523 ->
  PresizeResult b G (AguaLCheckLoadedCapacity.loaded input pins) origin s ->
  internRun b 4 (AtIntern b G (presized input pins) (machine s)) s.
Proof.
  intros Call Size Bytes Placed G Frame Distance Fuel Post.
  destruct Post as [Mem Kept PC Zero SP Table FuelKept Vec Image].
  pose proof (checker_trampoline_layout d target base size ip pp sp input pins Call Size) as Layout.
  assert (High : Z.of_nat (stackHigh G) = Z.of_nat (stackLow G) + 1073741824).
  { change (Z.of_nat (stackLow G + abiStack) = Z.of_nat (stackLow G) + 1073741824).
    rewrite Nat2Z.inj_add, abi_stack_value. reflexivity. }
  destruct (restored_bounds G origin (machine s) Layout High Distance SP) as [Bounds Room].
  destruct s as [t p]. cbn [pc] in PC. subst p.
  apply (intern_call_steps b G (presized input pins) t Layout Bounds Room Mem Table).
  - cbn [machine] in FuelKept. now rewrite FuelKept.
  - intros i I. exact (body_off_stack d target base size ip pp sp input pins _
      Call Size (Placed i I)).
  - intros i v Cell.
    assert (I : (i < List.length (map B internCallBytes))%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    pose proof (Placed i I) as Outside.
    pose proof (placed_outside d target base size ip pp sp input pins _ Call Size Outside) as Off.
    cbn [machine] in Kept.
    exact (eq_trans (Kept _ (or_introl Off))
      (eq_trans (Frame _ Outside) (Bytes i v Cell))).
Qed.

Theorem checker_to_intern b d target base size ip pp sp input pins extra :
  AbiCall base size ip pp sp input pins target d ->
  driverNeed <= Z.of_nat size ->
  Z.of_nat (List.length input) < halfModulus ->
  Z.of_nat (List.length pins) < halfModulus ->
  TotalFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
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
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReachesPresize b d (fun initial s =>
    (forall k, checkResult input pins k =
      if 21375 <? Z.of_nat (Datatypes.S (Datatypes.S k))
      then nameContinuation input pins initial k else AguaL.Error AguaL.OutOfFuel) /\
    totalRun b (presizeSteps input pins)
      (fun t => PresizeResult b G (AguaLCheckLoadedCapacity.loaded input pins) (machine s) t /\
        internRun b 4 (AtIntern b G (presized input pins) (machine t)) t) s).
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next Placed G.
  pose proof (checker_through_presize b d target base size ip pp sp input pins extra
    Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated) as Run.
  eapply reaches_post; [|exact Run].
  intros initial s [Source [_ [Frame [Distance [Fuel BodyRun]]]]].
  split.
  { intro k. rewrite (Source k), intern_continuation. reflexivity. }
  eapply total_post; [|exact BodyRun].
  intros t Post. split; [exact Post|].
  exact (after_return b d target base size ip pp sp input pins (machine s) t Call Size
    Next Placed Frame Distance Fuel Post).
Qed.

End X64DriverInternCall.
Print Assumptions X64DriverInternCall.checker_to_intern.
