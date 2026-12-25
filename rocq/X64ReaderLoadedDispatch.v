(** Attach the reader and compiled response to the actual CALL witness
    that the output proof uses. Keep the code for the mapped continuation,
    all choices and library return obligations. *)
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
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderLoadedDispatch.
Local Opaque heapBase heapSize inputBase stackPointer filePins checkerText mainEntry
  caller pltExecute callerExecute outputExecute numericExecute drive Joined
  AguaCheckerInlinedData0001.

Definition Execution image value input mode rs d :=
  let start := caller image 4194304 value heapBase heapSize inputBase stackPointer input mode rs d in
  let first := State start (site 4194304 1498871) in
  let before := mainEntry image 4194304 value heapBase heapSize inputBase stackPointer input mode rs d in
  let initial := callState before (returnPC 4194304) in
  exists bound, forall bits, exists steps final rest branch n out last l,
    let called := dispatched value (machine branch) out in
    (steps <= bound)%nat /\ (n <= 25)%nat /\
    drive pltExecute 10 first bits = Some (State initial (startPC 4194304),bits) /\
    drive pltExecute (9+Datatypes.S steps) first bits = Some (final,rest) /\
    drive pltExecute (9+(Datatypes.S steps+10+5)) first bits =
      Some (branch,X64PrintGuard.skip (X64PrintGuard.skip rest)) /\
    drive pltExecute (9+(Datatypes.S steps+10+5+n)) first bits = Some (out,last) /\
    drive pltExecute (9+(Datatypes.S steps+10+5+n)+1) first bits = Some (called,last) /\
    SourceResult input (filePins image) initial final branch out l /\
    Requested image value branch out l /\
    Joined first initial input (filePins image) bits steps final rest /\
    (forall resumed target, Incoming stackPointer (dmem start) target ->
      Restores 4194304 called resumed -> LibraryReturn 4194304 called resumed target) /\
    (forall resumed target choices,
      LibraryReturn 4194304 called resumed target ->
      exists m e tail, (m <= 4)%nat /\
        drive pltExecute m resumed choices = Some (State e target,tail) /\
        regs e RAX = W (statusOf l) /\
        regs e RSP = add (add (regs (machine branch) RSP) (W 8)) (W 8) /\
        dmem e = dmem (machine resumed)).

Theorem from_image image value input mode rs d extra :
  AguaLELFPrintRequest.Image image ->
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  filePins image = AguaCheckerInlinedData0001 ++ extra ->
  Execution image value input mode rs d.
Proof.
  intros (File & Select & Serial & Slice & PLT & Names & DataOK) Space Few Match.
  destruct (caller_guard image value input mode rs d File Select Serial Space Few)
    as (Start & Ready & Guard).
  pose proof (output_from_guard image input _ Slice Guard) as Trace.
  unfold OutputFrom in Trace. cbv beta zeta in Trace.
  destruct Trace as [bound All].
  cbv beta delta [Execution]. intros start first before initial.
  exists bound. intro bits.
  destruct (All bits) as (steps & final & rest & branch & n & out & last & Limit & Cost &
    Check & Reach & Send & Taken & Return & _ & _ & Arg1 & Arg2 & _ &
    Prior & After & OutputOK & SP & _ & Kept & Frame & Resume).
  assert (Entry : drive pltExecute 10 first bits = Some (State initial (startPC 4194304),bits)).
  { pose proof (X64ReaderLoadedCall.enter before bits
      (AguaLELFMainCall.next_step _ _ _ _ _ _ _ _ _ Ready bits)) as Jump.
    exact (lift_caller _ _ _ _
      (drive_more _ _ _ _ _ _ _ _ _ (Start bits) (lift_output _ _ _ _ (lift_drive _ _ _ _ Jump)))). }
  pose proof (joined first image before input extra bits steps final rest
    Space Match Ready Entry Check Return) as History.
  pose proof (caller_plt_loaded image checkerText 4194304 value heapBase heapSize
    inputBase stackPointer input mode rs d (dmem (machine out))
    (checker_slices_at _ _ File) PLT ltac:(lia) ltac:(rewrite stack_address;lia)
    ltac:(rewrite Nat2Z.inj_add, stack_address; unfold wordModulus;lia) Kept) as Loaded.
  pose proof (stub_pc _ _ _ OutputOK) as PC.
  pose proof (drive_more _ _ _ _ _ _ _ _ _ (Start bits) (lift_output _ _ _ _ Send)) as Stub.
  pose proof (checker_reply _ _ _ _ _ _ _ _ _ _ _ Return) as Reply.
  destruct (classify_call _ _ _ _ _ _ _ _ _ Reply Arg1 Arg2 OutputOK) as [l Result].
  pose proof (request_iff _ _ _ _ _ _ Result) as Accepted.
  assert (Agrees : pc branch = W (1499863+4194304) <-> AcceptRequest out).
  { split.
    - intro Given. exact (proj2 Accepted (proj1 Taken Given)).
    - intro Arg. exact (proj2 Taken (proj1 Accepted Arg)). }
  exists steps,final,rest,branch,n,out,last,l. cbv beta zeta.
  split; [exact Limit|]. split; [exact Cost|]. split; [exact Entry|].
  split; [exact (lift_caller _ _ _ _ (drive_more _ _ _ _ _ _ _ _ _ (Start bits)
    (lift_output _ _ _ _ (lift_drive _ _ _ _ Check))))|].
  split; [exact (lift_caller _ _ _ _ (drive_more _ _ _ _ _ _ _ _ _ (Start bits)
    (lift_output _ _ _ _ (lift_drive _ _ _ _ Reach))))|].
  split; [exact (lift_caller _ _ _ _ Stub)|].
  split; [exact (to_resolver_value _ _ _ _ _ _ _ _ Stub OutputOK Loaded)|].
  split.
  { exact (conj Return (conj Result (conj Accepted Agrees))). }
  split.
  { split; [exact (read_arguments _ _ _ _ _ _ _ _ DataOK Prior After Result)|].
    pose proof (dispatch_import image checkerText 4194304 value (machine branch) out
      (checker_slices_at _ _ File) Names Loaded) as Imports.
    rewrite (import_kind _ _ _ (proj2 (proj2 (proj2 Result))) PC) in Imports.
    exact Imports. }
  split; [exact History|]. split.
  - intros resumed target Old Restored.
    assert (Top : Z.of_nat (stackPointer+392) < wordModulus).
    { rewrite Nat2Z.inj_add,stack_address. unfold wordModulus. lia. }
    pose proof (incoming_call image 4194304 value heapBase heapSize inputBase
      stackPointer input mode rs d target Top Old) as Original.
    exact (restore_return 4194304 stackPointer (dmem initial) (machine branch) out
      (dispatched value (machine branch) out) resumed target Frame Original eq_refl SP
      (output_loaded _ _ _ After Slice) Restored).
  - intros resumed target choices Library.
    destruct (Resume resumed target choices Library) as (m & e & tail & Bound & Run & Exit & Facts).
    exists m,e,tail. split; [exact Bound|].
    split; [exact (lift_caller _ _ _ _ (lift_output _ _ _ _ Run))|].
    rewrite (proj1 (proj2 (proj2 Result))) in Exit. exact (conj Exit Facts).
Qed.
End X64ReaderLoadedDispatch.
Print Assumptions ConLeche.X64ReaderLoadedDispatch.X64ReaderLoadedDispatch.from_image.
