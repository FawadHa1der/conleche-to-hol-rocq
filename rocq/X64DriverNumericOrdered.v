(** All three witnesses start on the same stream at ca_start. The ROM
    and check_a executions use the suffix left by the first miss.
    The order relations include any residual flags, even if one of
    the three endpoints is reached strictly before another. *)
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
  X64FirstNumericTraversal X64DriverNumericFirstMiss X64DriverNumericOrder
  X64RomNamesLoop X64RomNamesRemaining X64NstrPush
  AguaL AguaCheckerTable.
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
  X64FirstNumericTraversal X64DriverNumericFirstMiss X64DriverNumericOrder
  X64RomNamesLoop X64RomNamesRemaining X64NstrPush.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverNumericOrdered.
Local Opaque drive numericExecute checkerTable checkerText missCount.
Local Opaque Ordered.

Definition SharedEndpoints b d G input pins bits steps terminal rest n tail y last :=
  exists k z zs j c cs,
    drive numericExecute (104+k) n tail = Some (z,zs) /\
    drive numericExecute k y last = Some (z,zs) /\
    drive numericExecute (missCount input pins+k)
      (State d (W (1675062+b))) bits = Some (z,zs) /\
    FirstNamesExit b G input pins n z /\
    NamesOutcome b G (machine n) (afterRomNamesCall b)
      (originalNames (Datatypes.S abiFuelM) (W 0) 51 1 (presized input pins))
      (walkRest (nstrPushed input pins)) z /\
    drive numericExecute j y last = Some (c,cs) /\
    drive numericExecute (missCount input pins+j)
      (State d (W (1675062+b))) bits = Some (c,cs) /\
    (X64DriverCheckAReturn.Stopped b input pins c \/ exists m, Normal b G input pins m c) /\
    Agreement b input pins c (machine terminal) /\
    Ordered k z zs j c cs /\
    Ordered (missCount input pins+k)%nat z zs steps terminal rest /\
    Ordered (missCount input pins+j)%nat c cs steps terminal rest.

Lemma join_endpoints b d G target input pins bits steps terminal rest n tail y last :
  drive numericExecute steps (State d (W (1675062+b))) bits = Some (terminal,rest) ->
  SplitAtMiss b d target bits steps terminal rest input pins y last ->
  FirstTraversalSuffix b G input pins n tail y last ->
  ChosenComparison b d G input pins bits terminal y last ->
  SharedEndpoints b d G input pins bits steps terminal rest n tail y last.
Proof.
  intros Whole [Prefix _] (k & z & zs & Call & Walk & Exit & Source)
    (j & c & cs & Check & Total & Cases & Same).
  pose proof (drive_more _ _ _ _ _ _ _ _ _ Prefix Walk) as Names.
  exists k,z,zs,j,c,cs.
  split; [exact Call|]. split; [exact Walk|]. split; [exact Names|].
  split; [exact Exit|]. split; [exact Source|]. split; [exact Check|].
  split; [exact Total|]. split; [exact Cases|]. split; [exact Same|].
  split; [exact (order_two _ _ _ _ _ _ _ _ Walk Check)|].
  split; [exact (order_two _ _ _ _ _ _ _ _ Names Whole)|].
  exact (order_two _ _ _ _ _ _ _ _ Total Whole).
Qed.

Local Opaque FirstTraversalSuffix ChosenComparison SplitAtMiss.
Theorem mapped_order b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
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
    SharedEndpoints b d G input pins abiBits steps terminal rest n tail y last.
Proof.
  intros Inputs High Bytes Separate G.
  pose proof Inputs as (_ & _ & _ & _ & [Low _] & _).
  destruct (mapped_first_miss b d target base size ip pp sp input pins extra
    Inputs High Bytes Separate) as [Source [bound ABI]].
  split; [exact Source|]. exists bound. intro abiBits.
  destruct (ABI abiBits) as
    (steps & terminal & rest & mid & u & v & w & a & s & t & more & out & p & r & tail & i & n &
      reader & parent & anon & x & y & last &
      Limit & Run & Return & Driver & Ready & TraceA & Fields & TraceCap & Pins & Trace &
      Began & Reached & Here & Split & At & Remaining & Moves &
      PointY & Saved & Keep & Later & Traversal & Chosen).
  exists steps,terminal,rest,mid,u,v,w,a,s,t,more,out,p,r,tail,i,n,reader,parent,anon,x,y,last.
  split; [exact Limit|]. split; [exact Run|]. split; [exact Return|].
  split; [exact Driver|]. split; [exact Ready|]. split; [exact TraceA|].
  split; [exact Fields|]. split; [exact TraceCap|]. split; [exact Pins|].
  split; [exact Trace|]. split; [exact Began|]. split; [exact Reached|].
  split; [exact Here|]. split; [exact Split|]. split; [exact At|].
  split; [exact Remaining|]. split; [exact Moves|]. split; [exact PointY|].
  split; [exact Saved|]. split; [exact Keep|]. split; [exact Later|].
  split; [exact Traversal|]. split; [exact Chosen|].
  split.
  - exact (order_comparison b d G target input pins abiBits steps terminal rest y last
      Low High (proj1 Driver) Run Chosen).
  - exact (join_endpoints b d G target input pins abiBits steps terminal rest n tail y last
      Run PointY Traversal Chosen).
Qed.
End X64DriverNumericOrdered.
