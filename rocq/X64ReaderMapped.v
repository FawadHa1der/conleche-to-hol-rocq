(** With the matching pin prefix and sufficient resources at entry,
    derive the full numeric return trace from one mapped linked image.
    The checker's internal resource and error alternatives remain. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64CheckModeFrame X64DriverCapReturn X64CheckAPinBytes X64PinObservation X64PinNumericStart
  X64PinLoopExit X64PresizeBodyBytes X64PresizeFrame X64PresizeRun X64DriverPresize
  X64InternCallBytes X64InternEntryBytes X64InternEntrySteps
  X64RomNamesBytes X64RomNamesDispatch X64DriverNanonFind X64NanonFindBytes
  X64DriverNanonMiss X64DriverRomBlock X64ExecutionBound X64NumericExecution
  X64StoreNumericSplit X64MatchedSegment X64ReaderAfterGuard X64ReaderAfterStores
  X64DriverCheckAComparison X64DriverNumericCheckA X64DriverNumericCapacity
  X64DriverNumericPins X64PresizeNumericBytes X64PresizeNumericReturn
  X64InternNumericBytes X64PresizeNumericFields
  AguaLPhysicalLayout AguaLAbiLayout AguaLCheckerImage AguaLInitialReaderAbi
  AguaLNumericChecker AguaLCheckerABIResult AguaLCheckLoadedCapacity
  AguaLCheckLoadedPresize AguaLCheckLoadedIntern AguaLCheckLoadedNames AguaLCheckLoadedReader
  X64MainMoves X64DriverCheckAReturn X64DriverCheckAComplete X64CheckAComparison
  X64DriverNumericPresize X64ReaderNumericCut X64ReaderNumericTrace
  X64FirstNumericTraversal X64DriverNumericFirstMiss X64DriverNumericOrder X64DriverNumericOrdered
  X64CheckerCallBytes X64FrontRejectSource X64ReplyContinuation
  X64ActualSource X64ActualStatus X64ActualReply X64ActualAligned
  X64DriverNumericAligned X64SeqTrace X64DriverNumericReturn
  X64Abi AguaLAbiCall X64ReaderInputs
  AguaLStatementContract AguaLStatementPost
  X64RomNamesLoop X64RomNamesRemaining X64NstrPush
  AguaL AguaCheckerTable AguaCheckerCompleteDriverExecution AguaCheckerInlinedData.
Import ListNotations X64Words X64 X64SetupStoreBytes X64TextImage
  X64CheckModeFrame X64DriverCapReturn X64CheckAPinBytes X64PinObservation X64PinNumericStart
  X64PinLoopExit X64PresizeBodyBytes X64PresizeFrame X64PresizeRun X64DriverPresize
  X64InternCallBytes X64InternEntryBytes X64InternEntrySteps
  X64RomNamesBytes X64RomNamesDispatch X64DriverNanonFind X64NanonFindBytes
  X64DriverNanonMiss X64DriverRomBlock X64ExecutionBound X64NumericExecution
  X64StoreNumericSplit X64MatchedSegment X64ReaderAfterGuard X64ReaderAfterStores
  X64DriverCheckAComparison X64DriverNumericCheckA X64DriverNumericCapacity
  X64DriverNumericPins X64PresizeNumericBytes X64PresizeNumericReturn
  X64InternNumericBytes X64PresizeNumericFields
  AguaLPhysicalLayout AguaLAbiLayout AguaLCheckerImage AguaLInitialReaderAbi
  AguaLNumericChecker AguaLCheckerABIResult AguaLCheckLoadedCapacity
  AguaLCheckLoadedPresize AguaLCheckLoadedIntern AguaLCheckLoadedNames AguaLCheckLoadedReader
  X64MainMoves X64DriverCheckAReturn X64DriverCheckAComplete X64CheckAComparison
  X64DriverNumericPresize X64ReaderNumericCut X64ReaderNumericTrace
  X64FirstNumericTraversal X64DriverNumericFirstMiss X64DriverNumericOrder X64DriverNumericOrdered
  X64CheckerCallBytes X64FrontRejectSource X64ReplyContinuation
  X64ActualSource X64ActualStatus X64ActualReply X64ActualAligned
  X64DriverNumericAligned X64SeqTrace X64DriverNumericReturn
  X64Abi AguaLAbiCall X64ReaderInputs
  AguaLStatementContract AguaLStatementPost
  X64RomNamesLoop X64RomNamesRemaining X64NstrPush.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderMapped.
Local Opaque checkerText checkerTable drive numericExecute Completed
  AlignedReply JointReply OrderedComparison SharedEndpoints.

Theorem reader_return b d target base size ip pp sp input pins extra :
  AbiCall base size ip pp sp input pins target d ->
  driverNeed <= Z.of_nat size ->
  Z.of_nat (List.length input) < halfModulus ->
  Z.of_nat (List.length pins) < halfModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  0 <= b ->
  2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  InitialSource input pins /\
  exists bound, forall abiBits, exists steps terminal rest mid u v w a s t more out p r tail i n reader parent anon x y last,
    (steps <= bound)%nat /\
    drive numericExecute steps (State d (W (1675062 + b))) abiBits = Some (terminal,rest) /\
    CheckerReturn b base size ip pp sp input pins d target terminal /\
    DriverOutcome d target input pins terminal /\
    ReadyAtEnter b d target G sp input pins u /\
    SplitAtCheckA b d target abiBits steps terminal rest mid u v w a /\
    ReadyAtCheckA b G sp input pins u v w a /\
    SplitAtCapacity b d target abiBits steps terminal rest mid a s t more /\
    ReadyAtPins b G input pins a s t /\
    SplitAtPresize b d target abiBits steps terminal rest more t out p /\
    BeganPins b G input pins a t out /\
    ReachedPresize b G (loaded input pins) (machine out) p /\
    ReadyAtPresize b d G base size sp input pins a t p /\
    SplitAtNames b d target abiBits steps terminal rest input pins more p r tail i n /\
    ReadyAtNames b d G base size sp input pins a p r i n /\
    FromFirstNames b d G base size sp input pins
      (fun y => forall bits, Compared b G input pins terminal y bits) a i n /\
    MissTrace b G input pins n tail reader parent anon x y last /\
    SplitAtMiss b d target abiBits steps terminal rest input pins y last /\
    RetainedCaller b G n y /\
    (forall q, CodeOutside base size sp q -> dmem (machine y) q = dmem d q) /\
    (forall bits, Compared b G input pins terminal y bits) /\
    FirstTraversalSuffix b G input pins n tail y last /\
    ChosenComparison b d G input pins abiBits terminal y last /\
    OrderedComparison b d G target input pins abiBits steps terminal rest y last /\
    SharedEndpoints b d G input pins abiBits steps terminal rest n tail y last /\
    AlignedReply b d target base size ip pp sp input pins abiBits a mid /\
    JointReply b d target base size ip pp sp input pins abiBits steps terminal rest a y last /\
    Completed b d target base size ip pp sp input pins abiBits steps terminal rest a mid.
Proof.
  intros Call Need Input Pins Match Low High Image Apart.
  exact (mapped_return b d target base size ip pp sp input pins extra
    (reader_inputs b d target base size ip pp sp input pins extra
      Call Need Input Pins Match Low High Image Apart)
    High Image Apart).
Qed.
End X64ReaderMapped.
