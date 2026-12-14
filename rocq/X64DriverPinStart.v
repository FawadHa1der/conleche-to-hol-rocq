(** Carry the loaded pin code from the driver through cap_check and RET.
    The loop then reaches the first mismatch or the presize_tables
    CALL. All three paths include the inlined interpreter observation. *)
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
Module X64DriverPinStart.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable initialHeap
  AguaCheckerInlinedFn0173 AguaCheckerInlinedFn0174 checkerGroups sequenceBytes
  guardRun tailRun prologueRun callRun checkModeRun capBodyBytes AguaCheckerInlinedProgram.

Definition PinPlacement b base size sp :=
  forall i, (i < 177)%nat -> CodeOutside base size sp (pinOffset b i).

Lemma pin_off_stack b d target base size ip pp sp input pins :
  AbiCall base size ip pp sp input pins target d ->
  driverNeed <= Z.of_nat size -> PinPlacement b base size sp ->
  PinOffStack b (abiLayout checkerTable base ip (List.length input) pp (List.length pins)).
Proof.
  intros Call Size Apart i I.
  exact (body_off_stack d target base size ip pp sp input pins _ Call Size (Apart i I)).
Qed.

Lemma pin_image_in_body b d target base size ip pp sp input pins ready before final initial s :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
    (called b d target) ready ->
  PinImage b (dmem d) -> PinPlacement b base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  let m := AguaL.setGlobal (initialHeap checkerTable input pins) 8 (W 3) in
  before = setupInput G 0 ready ->
  Entered G AguaCheckerInlinedFn0173 [] sp ready (imagePC b 55) m before ->
  Dispatched b G sp ready m before final ->
  AtCheckA b G sp ready m (machine final) initial ->
  AtCapCheck b G m (machine initial) s ->
  PinImage b (dmem (machine s)).
Proof.
  intros Call Size Mode Image Apart G m Before Entry Dispatch At Cap i v Byte.
  assert (I : (i < 177)%nat).
  { change (i < List.length (map B checkAPinBytes))%nat.
    apply nth_error_Some. rewrite Byte. discriminate. }
  pose proof (Apart i I) as Outside.
  change (dmem (machine s) (pinOffset b i) = Some v).
  rewrite (cap_frame _ _ _ _ _ Cap _ (body_off_stack d target base size ip pp sp
    input pins _ Call Size Outside)).
  pose proof (branch_execution b G sp ready m (machine final) initial At) as Result.
  destruct Result as [_ _ _ _ _ _ Mem _ _]. rewrite Mem.
  rewrite (dispatch_code_frame b d target base size ip pp sp input pins ready
    AguaCheckerInlinedFn0173 m before final (pinOffset b i) Call Size Mode Before Entry
    (proj1 Dispatch) Outside).
  exact (Image i v Byte).
Qed.

Lemma body_post b n (P Q : state -> Prop) s :
  (forall u, P u -> Q u) -> bodyRun b n P s -> bodyRun b n Q s.
Proof.
  intros Transfer. revert s. induction n as [|n IH]; intros s Path.
  - apply Transfer. exact Path.
  - cbn [bodyRun] in Path |- *. eapply All_mono; [exact IH|exact Path].
Qed.

Local Opaque capRun bodyRun pinRun PinObservation.

Definition pinSteps (n : nat) := if Z.of_nat n <? 21375 then 8%nat else 7%nat.
Definition PinOutcome b G input pins initial returned out :=
  let n := List.length pins in let m := AguaLCheckLoadedCapacity.loaded input pins in
  pc out = (if Z.of_nat n <? 21375 then pinErrorPC b else pinOffset b 61) /\
  machine out = pinCompared (pinInit (machine returned)) n /\
  PinFrame G m (machine out) /\ PinImage b (dmem (machine out)) /\
  PinObservation b G input pins initial out.

Lemma pin_guard_run b G sp ready input pins before initial start returned :
  let m := AguaLCheckLoadedCapacity.loaded input pins in
  LayoutOk G -> layoutTable G = checkerTable ->
  Z.of_nat (List.length pins) < wordModulus -> PinOffStack b G ->
  AtCheckA b G sp ready m before initial ->
  AtCapCheck b G m (machine initial) start ->
  CapReturned (machine start) (afterCapCall b) returned ->
  PinImage b (dmem (machine start)) ->
  pinRun b (pinSteps (List.length pins))
    (PinOutcome b G input pins initial returned) returned.
Proof.
  intros m Layout Table Size Apart Entry Cap Return Image.
  destruct (pin_return_frame b G sp ready m before initial start returned
    Layout Entry Cap Return) as [At Frame].
  assert (Bytes : PinImage b (dmem (machine returned))).
  { rewrite (same_memory _ _ (returned_frame _ _ _ Return)). exact Image. }
  assert (Room : CallRoom G (machine returned)).
  { pose proof (branch_bounds b G sp ready m before initial Entry) as Bounds.
    pose proof (cap_distance b G sp ready m before initial Layout Entry) as Space.
    unfold CallRoom. rewrite (pin_caller_stack _ _ _ _ _ _ Cap Return).
    exact (proj2 (cap_locals_bounds G (machine initial) (address (stackLow G))
      Bounds ltac:(lia))). }
  destruct returned as [d p]. cbn [pc] in At. subst p.
  eapply (pin_start_path b G input pins d); [exact Layout|exact Table|exact Size|
    exact Apart|exact Frame|exact Bytes|].
  cbn zeta. intros Kept Code. refine (conj eq_refl (conj eq_refl (conj Kept (conj Code _)))).
  exact (pin_observation b G sp ready input pins before initial d Layout Table Apart
    Size Entry Room Kept Code).
Qed.

Lemma steps_to_pin_guard : (11934 + 7 = 11941 /\ 11934 + 8 = 11942)%nat.
Proof. split; vm_compute; reflexivity. Qed.

Theorem checker_driver_through_pins b d target base size ip pp sp input pins :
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
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  let m := AguaL.setGlobal (initialHeap checkerTable input pins) 8 (W 3) in
  guardRun b 24
    (fun stores => tailRun b (10901 + 3)%nat
      (fun entry =>
        pc entry = enterPC b /\
        ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
          (called b d target) (machine entry) /\
        prologueRun 12
          (fun before =>
            pc before = burnPC b /\
            machine before = setupInput G 0 (machine entry) /\
            Entered G AguaCheckerInlinedFn0173 [] sp (machine entry)
              (imagePC b 55) m (machine before) /\
            callRun b 3 (fun final =>
              Dispatched b G sp (machine entry) m (machine before) final /\
              checkModeRun b 14 (fun initial =>
                AtCheckA b G sp (machine entry) m (machine final) initial /\
                capRun b 9 (fun s =>
                  AtCapCheck b G m (machine initial) s /\
                  bodyRun b 968 (fun returned =>
                    CapReturned (machine s) (afterCapCall b) returned /\
                    pinRun b (pinSteps (List.length pins))
                      (PinOutcome b G input pins initial returned) returned) s /\
                  (Z.of_nat (List.length pins) < 21375 -> forall k,
                    AguaL.run AguaCheckerInlinedProgram
                      (Datatypes.S (Datatypes.S (Datatypes.S k))) "check"%string [] m =
                      AguaL.Error (AguaL.Aborted (W 0))) /\
                  (forall fuel, AguaL.run AguaCheckerInlinedProgram (Datatypes.S fuel)
                    "cap_check"%string [] m = AguaL.Ok ([W 0],m))) initial) final) before)
          entry) stores)
    (State d (imagePC b 0)).
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Apart Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace.
  cbn zeta. assert (Enough : CapFits b).
  { destruct Fits. unfold CapFits. lia. }
  assert (Len : Z.of_nat (List.length pins) < wordModulus).
  { unfold halfModulus in Pins. unfold wordModulus. lia. }
  pose proof (checker_driver_through_cap_check b d target base size ip pp sp input pins Call Size
    Input Pins Enough Code Mode Guard Stores Placement Loaded Apart Image Outside CapBytes Place
    Body FitsBody)
    as Run.
  eapply guard_post; [|exact Run]. intros stores Tail.
  eapply tail_post; [|exact Tail]. intros entry [At [Ready Enter]].
  split; [exact At|]. split; [exact Ready|].
  eapply prologue_post; [|exact Enter]. intros before [PC [Setup [Entry Invoke]]].
  split; [exact PC|]. split; [exact Setup|]. split; [exact Entry|].
  eapply call_post; [|exact Invoke]. intros final [Dispatch ToA]. split; [exact Dispatch|].
  eapply mode_post; [|exact ToA]. intros initial [AtA CallCap]. split; [exact AtA|].
  eapply cap_post; [|exact CallCap]. intros s [Cap [ReturnRun Source]].
  split; [exact Cap|]. split.
  - eapply body_post; [|exact ReturnRun]. intros returned Return.
    split; [exact Return|].
    eapply (pin_guard_run b _ sp (machine entry) input pins (machine final) initial s returned).
    + exact (checker_trampoline_layout d target base size ip pp sp input pins Call Size).
    + reflexivity.
    + exact Len.
    + exact (pin_off_stack b d target base size ip pp sp input pins Call Size PinPlace).
    + exact AtA.
    + exact Cap.
    + exact Return.
    + exact (pin_image_in_body b d target base size ip pp sp input pins (machine entry)
        (machine before) final initial s Call Size Ready PinBytes PinPlace Setup Entry
        Dispatch AtA Cap).
  - split; [|exact Source]. intros Short k.
    exact (short_pins_abort b _ sp (machine entry) input pins (machine final) initial k AtA Short).
Qed.
End X64DriverPinStart.
Print Assumptions X64DriverPinStart.checker_driver_through_pins.
