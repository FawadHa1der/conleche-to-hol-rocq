(** Cut the actual main CALL out of the trace, and derive the earlier
    anonymous miss. Main returns to a mapped address below checker text.
    It cannot arrive there early during the store and reader prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64CallHoare
  X64ELFMainCall X64ELFMapping X64PrintGuard X64OutputSteps X64OutputBytes X64OutputPaths
  X64OutputReturn X64CallerExecution X64CallerBytes X64OutputData
  X64PLTImage X64PLTExecution X64PLTDispatch X64PLTSymbols
  AguaLELFMainCall AguaLELFCallerStack AguaLELFCallerReady AguaLELFChecker
  AguaLELFWholeImage AguaLELFPLT AguaLCheckerImage AguaLNumericChecker
  AguaLProcessStatus AguaLPendingDriver AguaLDriverPhaseHeap AguaLSourceOutput
  AguaLELFSourceOutput AguaLPrintedArgs.
Import X64Words X64 X64ExecutionBound X64CallHoare
  X64ELFMainCall X64ELFMapping X64PrintGuard X64OutputSteps X64OutputBytes X64OutputPaths
  X64OutputReturn X64CallerExecution X64CallerBytes X64OutputData
  X64PLTImage X64PLTExecution X64PLTDispatch X64PLTSymbols
  AguaLELFMainCall AguaLELFCallerStack AguaLELFCallerReady AguaLELFChecker
  AguaLELFWholeImage AguaLELFPLT AguaLCheckerImage AguaLNumericChecker
  AguaLProcessStatus AguaLPendingDriver AguaLDriverPhaseHeap AguaLSourceOutput
  AguaLELFSourceOutput AguaLPrintedArgs.
From ConLeche Require Import X64OutputBoundary X64MainReturnFrame AguaLPhysicalLayout.
Import X64OutputBoundary X64MainReturnFrame AguaLPhysicalLayout.
From ConLeche Require Import X64Abi X64NumericExecution X64MainMoves X64StoreNumericSplit X64MatchedSegment
  X64ReaderNumericTrace X64ReaderInputs X64ReaderLoadedTrace X64DriverNumericOrder
  X64OutputExecution X64OutputService X64OutputServiceModel
  AguaLInitialReaderAbi AguaLAbiCall AguaLCheckerABIResult AguaLELFWholeGuard
  AguaLELFOutput AguaLELFCallerOutput AguaLELFPrintRequest AguaLELFPrintBytes
  AguaLELFRequestImage AguaLELFCallerWord AguaLELFMainReturn AguaCheckerInlinedData.
Import X64Abi X64NumericExecution X64MainMoves X64StoreNumericSplit X64MatchedSegment
  X64ReaderNumericTrace X64ReaderInputs X64ReaderLoadedTrace X64DriverNumericOrder
  X64OutputExecution X64OutputService X64OutputServiceModel
  AguaLInitialReaderAbi AguaLAbiCall AguaLCheckerABIResult AguaLELFWholeGuard
  AguaLELFOutput AguaLELFCallerOutput AguaLELFPrintRequest AguaLELFPrintBytes
  AguaLELFRequestImage AguaLELFCallerWord AguaLELFMainReturn.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderLoadedCall.
Local Opaque checkerText heapBase heapSize inputBase stackPointer filePins
  AguaCheckerInlinedData0001 pltExecute callerExecute mainEntry missCount Path.

Lemma after_call before bits steps final rest :
  choose (numericExecute (State before (callPC 4194304))) bits =
    Some (State (callState before (returnPC 4194304)) (startPC 4194304),bits) ->
  drive numericExecute (Datatypes.S steps) (State before (callPC 4194304)) bits =
    Some (final,rest) ->
  drive numericExecute steps
    (State (callState before (returnPC 4194304)) (startPC 4194304)) bits = Some (final,rest).
Proof. intros Call Trace. cbn [drive] in Trace. rewrite Call in Trace. exact Trace. Qed.

Lemma outside : ~ InText 4194304 (returnPC 4194304).
Proof. unfold InText, returnPC. rewrite U_W, Z.mod_small by (unfold wordModulus; lia). lia. Qed.

Lemma enter before bits :
  choose (numericExecute (State before (callPC 4194304))) bits =
    Some (State (callState before (returnPC 4194304)) (startPC 4194304),bits) ->
  drive numericExecute 1 (State before (callPC 4194304)) bits =
    Some (State (callState before (returnPC 4194304)) (startPC 4194304),bits).
Proof. intro Call. cbn [drive]. rewrite Call. reflexivity. Qed.

Local Opaque drive numericExecute outputExecute.
Definition Joined first initial input pins bits steps final rest :=
  AbiCall heapBase heapSize inputBase (pinPointer 4194304) stackPointer
    input pins (returnPC 4194304) initial /\
  InitialSource input pins /\
  DriverOutcome initial (returnPC 4194304) input pins final /\
  drive numericExecute steps (State initial (startPC 4194304)) bits = Some (final,rest) /\
  exists y last,
    Path 4194304 initial (returnPC 4194304) heapBase heapSize inputBase
      (pinPointer 4194304) stackPointer input pins bits steps final rest y last /\
    drive numericExecute (missCount input pins) (State initial (startPC 4194304)) bits =
      Some (y,last) /\
    drive pltExecute (10+missCount input pins) first bits = Some (y,last) /\
    375542 <= Z.of_nat (10 + missCount input pins) <= 375638 /\
    exists k,
      steps = (missCount input pins+k)%nat /\
      drive numericExecute k y last = Some (final,rest) /\
      drive pltExecute k y last = Some (final,rest).

Theorem joined first image before input extra bits steps final rest :
  Z.of_nat (List.length input) <= 64110976827376 ->
  filePins image = AguaCheckerInlinedData0001 ++ extra ->
  AguaLELFMainCall.Ready 4194304 heapBase heapSize inputBase stackPointer
    input (filePins image) checkerText before ->
  let initial := callState before (returnPC 4194304) in
  drive pltExecute 10 first bits = Some (State initial (startPC 4194304),bits) ->
  drive numericExecute (Datatypes.S steps) (State before (callPC 4194304)) bits =
    Some (final,rest) ->
  CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
    input (filePins image) initial (returnPC 4194304) final ->
  Joined first initial input (filePins image) bits steps final rest.
Proof.
  intros Space Match [Step Text Apart Call] initial Entry Whole Return.
  pose proof (after_call before bits steps final rest (Step bits) Whole) as Check.
  assert (Need : driverNeed <= Z.of_nat heapSize).
  { rewrite allocation_size. unfold driverNeed. lia. }
  assert (Input : Z.of_nat (List.length input) < halfModulus)
    by (unfold halfModulus;lia).
  assert (Pins : Z.of_nat (List.length (filePins image)) < halfModulus)
    by (rewrite file_pins_size;unfold halfModulus;lia).
  assert (High : 2633170 + 4194304 < wordModulus) by (unfold wordModulus;lia).
  pose proof (reader_inputs 4194304 initial (returnPC 4194304)
    heapBase heapSize inputBase (pinPointer 4194304) stackPointer
    input (filePins image) extra Call Need Input Pins Match ltac:(lia) High Text Apart)
    as Inputs.
  destruct (on_return 4194304 initial (returnPC 4194304)
    heapBase heapSize inputBase (pinPointer 4194304) stackPointer
    input (filePins image) extra bits steps final rest Inputs High Text Apart Check Return)
    as (Origin & Result & y & last & [Prefix Cut] & Trace).
  split; [exact Call|]. split; [exact Origin|]. split; [exact Result|]. split; [exact Check|].
  exists y,last. split; [exact Trace|]. split; [exact Prefix|]. split.
  - exact (drive_more _ _ _ _ _ _ _ _ _ Entry
      (lift_caller _ _ _ _ (lift_output _ _ _ _ (lift_drive _ _ _ _ Prefix)))).
  - split.
    + rewrite Nat2Z.inj_add. pose proof (miss_count input (filePins image)). lia.
    + destruct (outside_cut _ _ _ _ _ _ _ _ Cut outside) as (k & Count & Suffix).
      exists k. split; [exact Count|]. split; [exact Suffix|].
      exact (lift_caller _ _ _ _ (lift_output _ _ _ _ (lift_drive _ _ _ _ Suffix))).
Qed.
End X64ReaderLoadedCall.
Print Assumptions ConLeche.X64ReaderLoadedCall.X64ReaderLoadedCall.after_call
  ConLeche.X64ReaderLoadedCall.X64ReaderLoadedCall.outside
  ConLeche.X64ReaderLoadedCall.X64ReaderLoadedCall.enter
  ConLeche.X64ReaderLoadedCall.X64ReaderLoadedCall.joined.
