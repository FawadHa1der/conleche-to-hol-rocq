(** The matched pin branch with two live outer slots. The driver
    hypotheses are exactly those used for the mapped first reader. *)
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
  X64PresizeBytes X64PresizeFrame X64PresizeFirst X64DriverPresize X64DriverRomBlock X64RomPairFrame X64CheckAOuter X64CheckASaved AguaCheckerInlinedData
  AguaLCheckLoadedPresize.
Import X64DriverPinStart X64PinLoopRun X64PinLoopExit
  X64PresizeBytes X64PresizeFrame X64PresizeFirst X64DriverPresize X64DriverRomBlock X64RomPairFrame X64CheckAOuter X64CheckASaved AguaLCheckLoadedPresize.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CheckAPrefix.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable initialHeap
  AguaCheckerInlinedFn0173 AguaCheckerInlinedFn0174 checkerGroups sequenceBytes
  guardRun tailRun prologueRun callRun checkModeRun capBodyBytes AguaCheckerInlinedProgram.

Local Opaque pinRun capRun bodyRun loopSteps AguaCheckerInlinedData0001 presizeRun
  presizeContinuation internContinuation.

Theorem measured_slots b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReachesPresize b d (fun _ s => Slots b G (machine s)).
Proof.
  intros Inputs Low High G. unfold ReaderInputs in Inputs.
  destruct Inputs as (Call & Size & Input & Pins & _ & Code & Mode & Guard & Stores & Placement &
    Loaded & Apart & Image & Outside & CapBytes & Place & Body & BodyPlace & Pin & PinPlace &
    Equal & Total & TotalPlace & _).
  assert (Fits : PinFits b) by (unfold PinFits; lia).
  pose proof (checker_driver_through_pins b d target base size ip pp sp input pins Call Size
    Input Pins Fits Code Mode Guard Stores Placement Loaded Apart Image Outside CapBytes Place
    Body BodyPlace Pin PinPlace) as Run.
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
    exact (presize_slots b G sp (machine entry) input pins (machine final)
      initial start returned out s
      (checker_trampoline_layout d target base size ip pp sp input pins Call Size)
      (abi_stack_size checkerTable base ip (List.length input) pp (List.length pins))
      AtA Cap Return Outcome Reached).
  - exact (False_rect _ (prefix_agrees pins _ extra j Equal Index Bad)).
Qed.
End X64CheckAPrefix.
