(** Start at main's signed job selection and use the return word
    actually installed by its CALL. The endpoint is a machine-level
    output service with an explicit return frame. *)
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
From ConLeche Require Import X64ReaderLoadedCall.
Import X64ReaderLoadedCall.
From ConLeche Require Import X64ReaderLoadedDispatch AguaLELFBufferedTrace.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderLoadedReturn.

Local Opaque heapBase heapSize stackPointer filePins linked mainEntry drive
  sourceLine lineBytes pltExecute Joined AguaCheckerInlinedData0001.

Definition Observed f value input mode rs d target (act : Service) :=
  let first := entry f value input mode rs d target in
  let initial := atChecker f value input mode rs d target in
  exists bound, forall bits, exists steps final rest branch out n l last,
    let called := dispatched value (machine branch) out in
    (steps <= bound)%nat /\ (n <= 25)%nat /\
    drive pltExecute 10 first bits = Some (State initial (startPC 4194304),bits) /\
    drive pltExecute (9+Datatypes.S steps) first bits = Some (final,rest) /\
    drive pltExecute (9+(Datatypes.S steps+10+5)) first bits =
      Some (branch,X64PrintGuard.skip (X64PrintGuard.skip rest)) /\
    drive pltExecute (9+(Datatypes.S steps+10+5+n)) first bits = Some (out,last) /\
    drive pltExecute (9+(Datatypes.S steps+10+5+n)+1) first bits =
      Some (called,last) /\
    Joined first initial input (filePins f) bits steps final rest /\
    SourceResult input (filePins f) initial final branch out l /\
    Requested (linked (octet f)) value branch out l /\
    Invocation value called (lineBytes l) /\
    (exists payload resumed, act called payload resumed) /\
    (forall payload resumed, act called payload resumed ->
      payload = lineBytes l /\
      (regs (machine final) RDX <> W 1 ->
        payload = lineBytes (sourceLine input (filePins f))) /\
      forall choices, exists m result tail,
        (m <= 4)%nat /\
        drive pltExecute m resumed choices = Some (State result target,tail) /\
        regs result RAX = W (statusOf l) /\
        regs result RSP = add (add (regs (machine branch) RSP) (W 8)) (W 8) /\
        dmem result = dmem (machine resumed) /\
        ReturnedCode input (filePins f) final result /\
        (U (regs result RAX) = 0 <-> payload = AguaLELFBufferedTrace.acceptBytes)).

Lemma accept_exit input pins initial final branch out l result payload :
  SourceResult input pins initial final branch out l ->
  ReturnedCode input pins final result ->
  payload = lineBytes l ->
  (U (regs result RAX) = 0 <-> payload = AguaLELFBufferedTrace.acceptBytes).
Proof.
  intros [_ [Observe [Request _]]] [Status _] Equal.
  rewrite Equal. pose proof (accept_pointer _ _ _ (proj2 (proj2 (proj2 Observe)))) as Ptr.
  exact (iff_trans Status (iff_trans (iff_sym Request)
    (iff_trans Ptr (iff_sym (AguaLELFBufferedTrace.accept_bytes l))))).
Qed.

Theorem from_file f value input mode rs d target act extra :
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  filePins f = AguaCheckerInlinedData0001 ++ extra ->
  Serves (entry f value input mode rs d target) value act ->
  Observed f value input mode rs d target act.
Proof.
  intros Space Few Match External.
  pose proof (X64ReaderLoadedDispatch.from_image (linked (octet f)) value
    input mode rs (place stackPointer target d) extra
    (proj1 (linked_image (octet f))) Space Few (eq_trans (linked_pins f) Match)) as Trace.
  unfold X64ReaderLoadedDispatch.Execution in Trace. cbv beta zeta in Trace.
  destruct Trace as [bound All]. unfold Observed. cbv beta zeta.
  exists bound. intro bits.
  destruct (All bits) as (steps & final & rest & branch & n & out & last & l &
    Limit & Cost & Entry & Check & Reach & Send & Jump &
    Source & Asked & History & Recover & Finish).
  destruct (delivered _ _ _ _ _ _ _ _ _ (proj1 (linked_image (octet f))) Source Asked)
    as [Saved Invoke].
  destruct (External _ bits _ _ _ Jump Saved Invoke) as [Returns ServiceOK].
  rewrite (linked_pins f) in Source,History.
  exists steps,final,rest,branch,out,n,l,last.
  split; [exact Limit|]. split; [exact Cost|].
  split; [exact Entry|]. split; [exact Check|]. split; [exact Reach|].
  split; [exact Send|]. split; [exact Jump|]. split; [exact History|].
  split; [exact Source|]. split; [exact Asked|]. split; [exact Invoke|].
  split; [exact Returns|].
  intros payload resumed Act.
  destruct (ServiceOK payload resumed Act) as [Output Frame].
  split; [exact Output|]. split.
  - intro Available. exact (eq_trans Output (f_equal lineBytes
      (live_result _ _ _ _ _ _ _ (proj1 (proj2 Source)) Available))).
  - intro choices.
    pose proof (start_word f value input mode rs d target Space) as IncomingWord.
    destruct (Finish resumed target choices (Recover resumed target IncomingWord Frame))
      as (m & result & tail & Bound & Tail & Exit & Stack & Preserved).
    exists m,result,tail. split; [exact Bound|]. split; [exact Tail|].
    split; [exact Exit|]. split; [exact Stack|]. split; [exact Preserved|].
    pose proof (status_source _ _ _ _ _ _ _ _ Source Exit) as Codes.
    split; [exact Codes|].
    exact (accept_exit _ _ _ _ _ _ _ _ _ Source Codes Output).
Qed.

Corollary default_model f (value : Z -> word) input rs d target extra :
  Z.of_nat (List.length input) <= 64110976827376 ->
  filePins f = AguaCheckerInlinedData0001 ++ extra ->
  value 2642560 <> value 2642472 ->
  Observed f value input (W 0) rs d target (model value).
Proof.
  intros Space Match Different.
  exact (from_file f value input (W 0) rs d target (model value) extra Space
    ltac:(change (0 < 2);lia) Match (model_serves _ value Different)).
Qed.
End X64ReaderLoadedReturn.
Print Assumptions ConLeche.X64ReaderLoadedReturn.X64ReaderLoadedReturn.accept_exit
  ConLeche.X64ReaderLoadedReturn.X64ReaderLoadedReturn.from_file
  ConLeche.X64ReaderLoadedReturn.X64ReaderLoadedReturn.default_model.
