(** Use the successful local execution twice, first for the actual
    continuation and separately for the mode and trampoline facts.
    Both applications refer to exactly the same reached state. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64DeclineBytes X64DriverEntryBytes
  X64SetupGuardBytes X64SetupStoreBytes X64SetupTailBytes X64CheckerTrampoline
  X64EnterPrologueBytes X64CheckerCallBytes X64CheckerDispatch X64CheckModeBytes
  X64CheckACapBytes X64CapBodyBytes X64CheckAPinBytes X64PinLoopRun X64RomNamesBytes
  X64DriverRomBlock X64ExecutionBound X64GuardNumericRun X64GuardNumericABI
  X64ReaderAfterGuard X64StoreNumericImage AguaL AguaLPhysicalMemory AguaLAbiLayout
  AguaLAbiGlobalCell AguaLAbiInitialHeap AguaLAbiModeSetup AguaLTrampolineInput
  AguaLTrampolineSetupInput AguaCheckerTable.
Import ListNotations X64Words X64 X64DeclineBytes X64DriverEntryBytes
  X64SetupGuardBytes X64SetupStoreBytes X64SetupTailBytes X64CheckerTrampoline
  X64EnterPrologueBytes X64CheckerCallBytes X64CheckerDispatch X64CheckModeBytes
  X64CheckACapBytes X64CapBodyBytes X64CheckAPinBytes X64PinLoopRun X64RomNamesBytes
  X64DriverRomBlock X64ExecutionBound X64GuardNumericRun X64GuardNumericABI
  X64ReaderAfterGuard X64StoreNumericImage AguaLPhysicalMemory AguaLAbiLayout
  AguaLAbiGlobalCell AguaLAbiInitialHeap AguaLAbiModeSetup AguaLTrampolineInput
  AguaLTrampolineSetupInput.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ReaderAfterStores.

Lemma tail_post_drive b n Q s :
  tailRun b n Q s -> forall bits t rest,
    drive (tailExecute b) n s bits = Some (t,rest) -> Q t.
Proof.
  revert s. induction n as [|n IH]; intros s Path bits t rest Run.
  - cbn [drive] in Run. injection Run as A B. subst t. exact Path.
  - change (All (tailRun b n Q) (tailExecute b s)) in Path.
    destruct (proj1 (choose_spec _ _) Path bits) as (v & mid & Step & Tail).
    cbn [drive] in Run. rewrite Step in Run. exact (IH v Tail mid t rest Run).
Qed.

Local Opaque guardRun guardExecute tailRun tailExecute drive checkerTable
  prologueRun callRun checkModeRun capRun bodyRun pinRun loopSteps at_presize storesStart.

Definition FromEnter b d G base size sp input pins Q :=
  let K := at_presize b d G base size sp input pins Q in
  prologueRun 12 (callRun b 3 (checkModeRun b 14
    (fun initial => capRun b 9 (bodyRun b 968
      (pinRun b 7 (pinRun b loopSteps (K initial)))) initial))).

Lemma through_stores b d G base size sp input pins Q :
  FromStores b d G base size sp input pins Q =
    tailRun b storeCount (FromEnter b d G base size sp input pins Q).
Proof. reflexivity. Qed.

Theorem after_stores b d G base size sp input pins Q s bits u rest :
  FromStores b d G base size sp input pins Q s ->
  drive (tailExecute b) storeCount s bits = Some (u,rest) ->
  FromEnter b d G base size sp input pins Q u.
Proof.
  rewrite through_stores. intros Run Trace.
  exact (tail_post_drive b storeCount _ s Run bits u rest Trace).
Qed.

Definition ReadyAtEnter b d target G sp input pins u :=
  pc u = enterPC b /\
  ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
    (called b d target) (machine u) /\
  TrampolineInput G [] sp (imagePC b 55) (machine u) /\
  MemRel G (AguaL.setGlobal (initialHeap checkerTable input pins) 8 (W 3)) (dmem (machine u)) /\
  EnterImage b (dmem (machine u)) /\
  ProloguePlacement b G sp /\
  BytesAt (dmem (setupInput G 0 (machine u))) (burnPC b) checkerCallBytes.

Theorem reader_at_enter b d target base size ip pp sp input pins extra bits mid u :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  drive (guardExecute b) 24 (State d (imagePC b 0)) bits =
    Some (storesStart b d target,mid) ->
  drive (tailExecute b) storeCount (storesStart b d target) mid = Some (u,mid) ->
  ReadyAtEnter b d target
    (abiLayout checkerTable base ip (List.length input) pp (List.length pins)) sp input pins u.
Proof.
  intros (Call & Size & Input & Pins & Fits & Code & Mode & Guard & Stores & Placement &
    Loaded & Dispatch & _) Head Tail.
  assert (Bounds : GuardFits b) by (unfold RomNamesFits in Fits; unfold GuardFits; lia).
  pose proof (checker_driver_to_trampoline b d target base size ip pp sp input pins
    Call Size Input Pins Bounds Code Mode Guard Stores Placement) as Run.
  pose proof (guard_post_drive b 24 _ (State d (imagePC b 0)) Run bits
    (storesStart b d target) mid Head) as Later.
  destruct (tail_post_drive b storeCount _ (storesStart b d target) Later mid u mid Tail)
    as [At [Setup [Trampoline Memory]]].
  split; [exact At|]. split; [exact Setup|]. split; [exact Trampoline|].
  split; [exact Memory|].
  exact (dispatch_frames b d target base size ip pp sp input pins (machine u)
    Call Size Setup Trampoline Loaded Dispatch).
Qed.
End X64ReaderAfterStores.
