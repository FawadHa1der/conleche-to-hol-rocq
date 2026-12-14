(** Carry the placed intern_reserved_pins entry code from the original
    driver through the presize writes, the caller's local-2 spill and
    the second CALL at the same stack address. The length comparison uses
    the array on the updated heap and the source's exact guard. *)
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
From ConLeche Require Import X64DriverPresizeReturn X64InternCallBytes AguaLCheckLoadedIntern
  AguaLCheckLoadedNames.
Import X64DriverPresizeReturn X64InternCallBytes AguaLCheckLoadedIntern AguaLCheckLoadedNames.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLCompilerFuel X64Frames X64FullFrame X64CallHoare X64DriverInternCall
  X64InternEntryBytes X64InternEntrySteps AguaLStackFrames.
Import AguaLCompilerFuel X64Frames X64FullFrame X64CallHoare X64DriverInternCall
  X64InternEntryBytes X64InternEntrySteps AguaLStackFrames.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
From ConLeche Require Import X64RomNamesBytes X64RomNamesHead X64RomNamesDispatch.
Import X64RomNamesBytes X64RomNamesHead X64RomNamesDispatch.
Open Scope Z_scope.
Open Scope list_scope.
Module X64DriverRomNames.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable initialHeap
  checkerGroups sequenceBytes AguaCheckerInlinedData0001 fullPresizeBytes
  presizeSteps AguaCheckerInlinedProgram AguaLCheckLoadedCapacity.loaded
  AguaLCheckLoadedCapacity.binaryLength presized internContinuation nameContinuation walkContinuation
  ReachesPresize totalRun internEntryRun.

Definition InternEntryPlacement b base size sp :=
  forall i, (i < 71)%nat -> CodeOutside base size sp (internEntryOffset b i).

Lemma intern_post b n (P Q : state -> Prop) s :
  (forall t, P t -> Q t) -> internRun b n P s -> internRun b n Q s.
Proof.
  intros Next. revert s. induction n as [|n IH]; intros s Run.
  - apply Next. exact Run.
  - cbn [internRun] in Run |- *. eapply All_mono; [exact IH|exact Run].
Qed.
Local Opaque internRun.

Lemma intern_vector_length input pins :
  71 <= U (AguaL.len64 (presized input pins) (AguaL.tier0 128)).
Proof.
  rewrite presized_length. apply Z.ltb_ge. exact vector_fits.
Qed.

Lemma intern_state_stack b d : regs (internState b d) RSP = callSP d.
Proof. unfold internState. rewrite call_stack. reflexivity. Qed.

Lemma intern_state_outside b G d q :
  LayoutOk G -> FrameBounds G d 7 -> CallRoom G d -> ~ InStack G (Z.to_nat (U q)) ->
  dmem (internState b d) q = dmem d q.
Proof.
  intros Layout Bounds Room Outside. unfold internState.
  rewrite (full_memory (call_effects (burned (internSpill d)) (afterInternCall b))).
  - change (dmem (pinWrite d 16 (regs d RAX)) q = dmem d q).
    apply pin_write_outside. intros [j [J Eq]]. subst q. apply Outside.
    rewrite offset_add, (@frame_offset_coordinate G d 7 (16+j) Layout Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 7 (16+j) Bounds ltac:(lia)).
  - intro Hit. apply Outside. exact (@call_region_stack G d 7 Bounds Room q Hit).
Qed.

(** The RET from presize released a word and the new CALL consumed it.
    Only the return address and the local spill can have changed since
    RET. Code outside the ABI region also survived the presize stores. *)
Lemma after_intern b d target base size ip pp sp input pins origin t u :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  InternEntryImage b (dmem d) -> InternEntryPlacement b base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  (forall q, CodeOutside base size sp q -> dmem origin q = dmem d q) ->
  U (regs origin RSP) - Z.of_nat (stackLow G) = 1073741752 ->
  PresizeResult b G (AguaLCheckLoadedCapacity.loaded input pins) origin t ->
  AtIntern b G (presized input pins) (machine t) u ->
  (forall q, CodeOutside base size sp q -> dmem (machine u) q = dmem d q) /\
  internEntryRun b 13 (fun v => AtRomNames b G (presized input pins) v /\
    CallerKept (dmem (machine u)) v /\
    forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q) u.
Proof.
  intros Call Size Bytes Placed G Frame Distance Post Entry.
  pose proof (checker_trampoline_layout d target base size ip pp sp input pins Call Size) as Layout.
  pose proof (result_sp _ _ _ _ _ Post) as SP.
  pose proof (intern_exact _ _ _ _ _ Entry) as Exact.
  assert (High : Z.of_nat (stackHigh G) = Z.of_nat (stackLow G) + 1073741824).
  { change (Z.of_nat (stackLow G + abiStack) = Z.of_nat (stackLow G) + 1073741824).
    rewrite Nat2Z.inj_add, abi_stack_value. reflexivity. }
  destruct (restored_bounds G origin (machine t) Layout High Distance SP) as [Bounds Room].
  assert (Keep : forall q, CodeOutside base size sp q -> dmem (machine u) q = dmem d q).
  { intros q Outside. rewrite Exact.
    pose proof (placed_outside d target base size ip pp sp input pins q Call Size Outside) as Off.
    exact (eq_trans (intern_state_outside b G (machine t) q Layout Bounds Room (proj1 Off))
      (eq_trans (result_frame _ _ _ _ _ Post q (or_introl Off)) (Frame q Outside))). }
  assert (Dist : U (regs (machine u) RSP) - Z.of_nat (stackLow G) = 1073741752).
  { rewrite Exact, intern_state_stack. unfold callSP. now rewrite SP, add_sub_restore. }
  assert (Image : InternEntryImage b (dmem (machine u))).
  { intros i x Cell.
    assert (I : (i < List.length (map B internEntryBytes))%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    exact (eq_trans (Keep _ (Placed i I)) (Bytes i x Cell)). }
  assert (Apart : InternEntryOffStack b G).
  { intros i I. exact (body_off_stack d target base size ip pp sp input pins _
      Call Size (Placed i I)). }
  split; [exact Keep|].
  eapply intern_entry_post; [|exact (first_names_call_frame b G (presized input pins)
    (machine t) u Layout eq_refl Entry Dist (intern_vector_length input pins) Image Apart)].
  intros v [At [Saved Kept]]. split; [exact At|]. split; [exact Saved|].
  intros q Outside. exact (eq_trans (Kept q (body_off_stack d target base size ip pp sp
    input pins q Call Size Outside)) (Keep q Outside)).
Qed.

Theorem checker_to_rom_names b d target base size ip pp sp input pins extra :
  AbiCall base size ip pp sp input pins target d ->
  driverNeed <= Z.of_nat size ->
  Z.of_nat (List.length input) < halfModulus ->
  Z.of_nat (List.length pins) < halfModulus ->
  InternEntryFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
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
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReachesPresize b d (fun initial s =>
    (forall k, checkResult input pins k =
      if 21375 <? Z.of_nat (Datatypes.S (Datatypes.S k))
      then walkContinuation input pins initial k else AguaL.Error AguaL.OutOfFuel) /\
    totalRun b (presizeSteps input pins)
      (fun t => PresizeResult b G (AguaLCheckLoadedCapacity.loaded input pins) (machine s) t /\
        internRun b 4 (fun u => AtIntern b G (presized input pins) (machine t) u /\
          (forall q, CodeOutside base size sp q -> dmem (machine u) q = dmem d q) /\
          internEntryRun b 13 (fun v => AtRomNames b G (presized input pins) v /\
            CallerKept (dmem (machine u)) v /\
            forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q) u) t) s).
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next Placed Entry
    EntryPlace G.
  assert (Enough : TotalFits b).
  { destruct Fits. unfold TotalFits. lia. }
  pose proof (checker_through_presize b d target base size ip pp sp input pins extra
    Call Size Input Pins Enough Code Mode Guard Stores Placement Loaded Dispatch Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated) as Run.
  eapply reaches_post; [|exact Run].
  intros initial s [Source [_ [Frame [Distance [Fuel BodyRun]]]]].
  split.
  { intro k. rewrite (Source k), intern_continuation, checker_traversals. reflexivity. }
  eapply total_post; [|exact BodyRun].
  intros t Post. split; [exact Post|].
  pose proof (after_return b d target base size ip pp sp input pins (machine s) t Call Size
    Next Placed Frame Distance Fuel Post) as Invoke.
  eapply intern_post; [|exact Invoke].
  intros u At. split; [exact At|].
  exact (after_intern b d target base size ip pp sp input pins (machine s) t u Call Size
    Entry EntryPlace Frame Distance Post At).
Qed.

Local Opaque romNamesRun.

Definition RomNamesPlacement b base size sp :=
  forall i, (i < 166)%nat -> CodeOutside base size sp (romNamesOffset b i).

Lemma first_reader b G m s :
  LayoutOk G -> RomNamesOffStack b G -> AtRomNames b G m s ->
  RomNamesImage b (dmem (machine s)) ->
  romNamesRun b 14 (AtRomName b G m (W 0) (W 51) (W 1)
    (afterRomNamesCall b) (machine s)) s.
Proof.
  intros Layout Apart At Image.
  pose proof (rom_names_dispatch b G m (W 0) (W 51) (W 1) (afterRomNamesCall b) s
    Layout Apart (first_rom_names_entry b G m s At Image)) as Run.
  rewrite (names_fuel _ _ _ _ At) in Run. exact Run.
Qed.

(** Matching pins and the actual generated presize result reach the
    reader for the very first ROM name. The image premise concerns
    original memory, before any mode writes or checker stores. *)
Theorem checker_to_rom_name b d target base size ip pp sp input pins extra :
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
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReachesPresize b d (fun initial s =>
    (forall k, checkResult input pins k =
      if 21375 <? Z.of_nat (Datatypes.S (Datatypes.S k))
      then walkContinuation input pins initial k else AguaL.Error AguaL.OutOfFuel) /\
    totalRun b (presizeSteps input pins)
      (fun t => PresizeResult b G (AguaLCheckLoadedCapacity.loaded input pins) (machine s) t /\
        internRun b 4 (fun u => AtIntern b G (presized input pins) (machine t) u /\
          (forall q, CodeOutside base size sp q -> dmem (machine u) q = dmem d q) /\
          internEntryRun b 13 (fun v => AtRomNames b G (presized input pins) v /\
            CallerKept (dmem (machine u)) v /\
            (forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q) /\
            romNamesRun b 14 (AtRomName b G (presized input pins)
              (W 0) (W 51) (W 1) (afterRomNamesCall b) (machine v)) v) u) t) s).
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next Placed Entry
    EntryPlace Names NamesPlace G.
  assert (Enough : InternEntryFits b).
  { destruct Fits. unfold InternEntryFits. lia. }
  pose proof (checker_to_rom_names b d target base size ip pp sp input pins extra
    Call Size Input Pins Enough Code Mode Guard Stores Placement Loaded Dispatch Image Outside
    CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next Placed Entry
    EntryPlace) as Run.
  eapply reaches_post; [|exact Run].
  intros initial s [Source BodyRun]. split; [exact Source|].
  eapply total_post; [|exact BodyRun].
  intros t [Post Invoke]. split; [exact Post|].
  eapply intern_post; [|exact Invoke].
  intros u [At [Frame Step]]. split; [exact At|]. split; [exact Frame|].
  eapply intern_entry_post; [|exact Step].
  intros v [Ready [Saved Kept]]. split; [exact Ready|].
  split; [exact Saved|]. split; [exact Kept|].
  apply (first_reader b G (presized input pins) v); [| |exact Ready|].
  - exact (checker_trampoline_layout d target base size ip pp sp input pins Call Size).
  - intros i I. exact (body_off_stack d target base size ip pp sp input pins _
      Call Size (NamesPlace i I)).
  - intros i x Cell.
    assert (I : (i < List.length (map B romNamesBytes))%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    exact (eq_trans (Kept _ (NamesPlace i I)) (Names i x Cell)).
Qed.

End X64DriverRomNames.
Print Assumptions X64DriverRomNames.checker_to_rom_name.
Print Assumptions X64DriverRomNames.checker_to_rom_names.
