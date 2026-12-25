(** Enrich an existing numeric ABI return, retaining its exact length, state,
    and suffix. This matters when the target is a mapped continuation in
    main. Choosing another return witness would lose the output trace. *)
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
From ConLeche Require Import X64DriverRomChild X64DriverCheckAMapped
  X64GuardNumericRun X64GuardNumericSplit X64StoreNumericImage X64ReaderMapped.
Import X64DriverRomChild X64DriverCheckAMapped X64GuardNumericRun
  X64GuardNumericSplit X64StoreNumericImage.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderLoadedTrace.

Definition Path b d target base size ip pp sp input pins abiBits steps terminal rest y last :=
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  exists mid u v w a s t more out p r tail i n reader parent anon x,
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

Local Opaque drive numericExecute checkerTable checkerText AlignedReply JointReply
  Completed SharedEndpoints OrderedComparison ReadyAtEnter ReadyAtPins
  ReadyAtPresize ReadyAtNames FirstTraversalSuffix Compared ThroughMiss
  FromStores FromEnter FromCheckA FromCapacity FromFirstNames storesStart
  SplitAtCheckA SplitAtCapacity SplitAtPresize SplitAtNames SplitAtMiss.

Theorem on_return b d target base size ip pp sp input pins extra bits steps terminal rest :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  drive numericExecute steps (State d (W (1675062+b))) bits = Some (terminal,rest) ->
  CheckerReturn b base size ip pp sp input pins d target terminal ->
  InitialSource input pins /\ DriverOutcome d target input pins terminal /\
  exists y last,
    SplitAtMiss b d target bits steps terminal rest input pins y last /\
    Path b d target base size ip pp sp input pins bits steps terminal rest y last.
Proof.
  intros Inputs High Bytes Separate Run Return.
  pose proof Inputs as (Call & _ & _ & _ & [Low _] & _).
  pose proof (driver_outcome b base size ip pp sp input pins d target terminal Call Return) as Driver.
  pose proof (proj1 Driver) as PC.
  set (G := abiLayout checkerTable base ip (List.length input) pp (List.length pins)).
  set (Q := fun y => forall flags, Compared b G input pins terminal y flags).
  destruct (mapped_outcome b d target base size ip pp sp input pins extra Inputs High Bytes Separate)
    as [Source Reader].
  split; [exact Source|]. split; [exact Driver|].
  assert (Trace : ThroughMiss b d G base size sp input pins Q).
  { eapply (map_miss b d G base size sp input pins); [|exact Reader].
    intros w r t x y _ _ _ _ _ Later flags.
    exact (compare_outcome b G input pins terminal y flags
      (proj1 (proj2 (proj2 Return))) (Later flags)). }
  destruct (X64GuardNumericSplit.split_guard b d target base size ip pp sp input pins extra
    bits steps terminal rest Inputs Run PC) as [mid Head].
  pose proof (proj1 (proj2 Head)) as Guard.
  pose proof (store_inputs b d target base size ip pp sp input pins extra bits
    (storesStart b d target) mid Inputs Guard) as Stores.
  pose proof (after_guard b d G base size sp input pins Q bits
    (storesStart b d target) mid Trace Guard) as Start.
  pose proof (paired_reader b d target base size ip pp sp input pins extra Inputs Stores) as Pair.
  destruct (paired_complete _ _ _ _ Pair) as (u & _ & Replay).
  destruct (Replay mid) as [Numeric LocalRun].
  pose proof (split_stores b d target bits steps terminal rest mid u _
    Head Pair Numeric LocalRun PC) as Entry.
  pose proof (reader_at_enter b d target base size ip pp sp input pins extra bits mid u
    Inputs Guard LocalRun) as Ready.
  pose proof (after_stores b d G base size sp input pins Q
    (storesStart b d target) mid u mid Start LocalRun) as Tail.
  destruct (reader_check_a b d target base size ip pp sp input pins extra Q
    bits steps terminal rest mid u Inputs PC Entry Ready Tail)
    as (v & w & a & TraceA & Fields & A).
  destruct (reader_capacity b d target base size ip pp sp input pins extra Q
    bits steps terminal rest mid u v w a Inputs PC TraceA Ready Fields A)
    as (s & t & more & TraceCap & Pins & B).
  destruct (reader_pins b d target base size ip pp sp input pins extra Q
    bits steps terminal rest mid u v w a s t more Inputs PC TraceCap Ready Fields Pins B)
    as (out & p & TracePins & Began & Reached & Here & C).
  pose proof Fields as [_ [_ [_ [Layout _]]]].
  destruct (reader_presize b d target base size ip pp sp input pins extra Q
    bits steps terminal rest more a t out p Inputs PC TracePins Layout Here C)
    as (r & tail & i & n & Split & At & Remainder).
  destruct (reader_first_miss b d target base size ip pp sp input pins extra Q
    bits steps terminal rest more a p r tail i n Inputs PC Split Layout At Remainder)
    as (reader & parent & anon & x & y & last & Moves & PointY & Saved & Keep & Later).
  exists y,last. split; [exact PointY|].
  pose proof (mapped_first_traversal b d target base size ip pp sp input pins extra a p r i n
    Inputs High Bytes Separate Layout Source At tail y last
    (mt_leg _ _ _ _ _ _ _ _ _ _ _ _ Moves)) as Traversal.
  pose proof (same_comparison b d G target input pins bits steps terminal rest y last
    PointY (Later last)) as Chosen.
  pose proof (order_comparison b d G target input pins bits steps terminal rest y last
    Low High PC Run Chosen) as Order.
  pose proof (same_stream_reply b d target base size ip pp sp input pins extra bits
    steps terminal rest mid u v w a Inputs High Bytes Separate Ready TraceA Fields) as Reply.
  exists mid,u,v,w,a,s,t,more,out,p,r,tail,i,n,reader,parent,anon,x.
  split; [exact Ready|]. split; [exact TraceA|]. split; [exact Fields|].
  split; [exact TraceCap|]. split; [exact Pins|]. split; [exact TracePins|].
  split; [exact Began|]. split; [exact Reached|]. split; [exact Here|].
  split; [exact Split|]. split; [exact At|]. split; [exact Remainder|].
  split; [exact Moves|]. split; [exact PointY|]. split; [exact Saved|].
  split; [exact Keep|]. split; [exact Later|]. split; [exact Traversal|].
  split; [exact Chosen|]. split; [exact Order|].
  split; [exact (join_endpoints b d G target input pins bits steps terminal rest n tail y last
    Run PointY Traversal Chosen)|].
  split; [exact Reply|].
  split; [exact (compare_chosen b d target base size ip pp sp input pins bits
    steps terminal rest a mid y last Run Reply Order)|].
  exact (finish_aligned b d target base size ip pp sp input pins extra bits
    steps terminal rest a mid Inputs High Bytes Separate Run Return Reply).
Qed.
End X64ReaderLoadedTrace.
Print Assumptions ConLeche.X64ReaderLoadedTrace.X64ReaderLoadedTrace.on_return.
