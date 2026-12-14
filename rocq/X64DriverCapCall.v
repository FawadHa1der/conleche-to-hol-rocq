(** Compose the nine-instruction cap_check call with execution from the
    original mode-3 driver image. The only additional image comes from
    the initial caller. Its survival through every store is proved below. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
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
Module X64DriverCapCall.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable initialHeap
  AguaCheckerInlinedFn0173 AguaCheckerInlinedFn0174 checkerGroups sequenceBytes
  guardRun tailRun prologueRun callRun checkModeRun.

Definition CapPlacement b base size sp :=
  forall i, (i < 42)%nat -> CodeOutside base size sp (capOffset b i).

Lemma cap_stack_separation b d target base size ip pp sp input pins :
  AbiCall base size ip pp sp input pins target d ->
  driverNeed <= Z.of_nat size ->
  CapPlacement b base size sp ->
  CapOffStack b (abiLayout checkerTable base ip (List.length input) pp (List.length pins)).
Proof.
  intros Call Size Apart i I Stack.
  assert (Small : (abiNeed checkerTable <= size)%nat).
  { rewrite <- checker_entry_size in Size. apply Nat2Z.inj_le in Size.
    unfold drvNeed in Size. lia. }
  pose proof (abi_call_geometry checkerTable base size ip pp sp input pins
    target d Call Small) as Geometry.
  apply (Apart i I (Z.to_nat (U (capOffset b i)))).
  - left. exact (@abi_stack_region checkerTable base size ip (List.length input)
      pp (List.length pins) _ checker_abi_table_valid Geometry Stack).
  - symmetry. apply address_coordinate.
Qed.

Lemma cap_image_before_call b d target base size ip pp sp input pins ready before final initial :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
    (called b d target) ready ->
  CapImage b (dmem d) -> CapPlacement b base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  let m := AguaL.setGlobal (initialHeap checkerTable input pins) 8 (W 3) in
  before = setupInput G 0 ready ->
  Entered G AguaCheckerInlinedFn0173 [] sp ready (imagePC b 55) m before ->
  Dispatched b G sp ready m before final ->
  AtCheckA b G sp ready m (machine final) initial ->
  CapImage b (dmem (machine initial)).
Proof.
  intros Call Size Mode Image Apart G m Before Entry Dispatch At.
  pose proof (branch_execution b G sp ready m (machine final) initial At) as Result.
  destruct Result as [_ _ _ _ _ _ Mem _ _]. rewrite Mem.
  intros i v Byte.
  assert (I : (i < 42)%nat).
  { change (i < List.length (map B checkACapBytes))%nat.
    apply nth_error_Some. rewrite Byte. discriminate. }
  rewrite (dispatch_code_frame b d target base size ip pp sp input pins ready
    AguaCheckerInlinedFn0173 m before final (offset (checkAPC b) i) Call Size Mode Before Entry
    (proj1 Dispatch) (Apart i I)).
  exact (Image i v Byte).
Qed.

Lemma steps_to_cap : (24 + (10901 + 3) + 12 + 3 + 14 + 9 = 10966)%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem checker_driver_to_cap_check b d target base size ip pp sp input pins :
  AbiCall base size ip pp sp input pins target d ->
  driverNeed <= Z.of_nat size ->
  Z.of_nat (List.length input) < halfModulus ->
  Z.of_nat (List.length pins) < halfModulus ->
  CapFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
  GuardImage b (dmem d) ->
  BytesAt (dmem d) (guardPC b 39) (sequenceBytes checkerGroups ++ tailBytes) ->
  CodePlacement b base size sp checkerGroups tailBytes ->
  BytesAt (dmem d) (enterPC b) dispatchBytes ->
  DispatchPlacement b base size sp ->
  CheckModeImage b (dmem d) -> ModeCodeOutside b base size sp ->
  CapImage b (dmem d) -> CapPlacement b base size sp ->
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
                capRun b 9 (AtCapCheck b G m (machine initial)) initial) final) before)
          entry) stores)
    (State d (imagePC b 0)).
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Apart Image Outside
    CapBytes Place.
  cbn zeta.
  assert (Enough : CheckModeFits b).
  { destruct Fits. unfold CheckModeFits. lia. }
  pose proof (checker_driver_to_check_a b d target base size ip pp sp input pins Call Size
    Input Pins Enough Code Mode Guard Stores Placement Loaded Apart Image Outside) as Run.
  eapply guard_post; [|exact Run]. intros stores Tail.
  eapply tail_post; [|exact Tail]. intros entry [At [Ready Enter]].
  split; [exact At|]. split; [exact Ready|].
  eapply prologue_post; [|exact Enter]. intros before [PC [Setup [Entry Invoke]]].
  split; [exact PC|]. split; [exact Setup|]. split; [exact Entry|].
  eapply call_post; [|exact Invoke]. intros final [Dispatch ToA]. split; [exact Dispatch|].
  eapply mode_post; [|exact ToA]. intros initial AtA. split; [exact AtA|].
  eapply at_check_a_to_cap.
  - exact (checker_trampoline_layout d target base size ip pp sp input pins Call Size).
  - exact AtA.
  - exact (cap_image_before_call b d target base size ip pp sp input pins (machine entry)
      (machine before) final initial Call Size Ready CapBytes Place Setup Entry Dispatch AtA).
  - exact (cap_stack_separation b d target base size ip pp sp input pins Call Size Place).
Qed.
End X64DriverCapCall.
Print Assumptions X64DriverCapCall.checker_driver_to_cap_check.
