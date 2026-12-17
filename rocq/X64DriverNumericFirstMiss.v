(** Same original ABI bound, earlier-target classification and stream.
    The compiled first traversal and the compared check_a suffix both
    run from the actual first miss with exactly the remaining choices. *)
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
  X64FirstNumericTraversal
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
  X64FirstNumericTraversal.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverNumericFirstMiss.
Local Opaque drive numericExecute checkerTable checkerText missCount.

Definition ChosenComparison b d G input pins bits terminal y last :=
  exists k u tail,
    drive numericExecute k y last = Some (u,tail) /\
    drive numericExecute (missCount input pins+k)
      (State d (W (1675062+b))) bits = Some (u,tail) /\
    (Stopped b input pins u \/ exists m, Normal b G input pins m u) /\
    Agreement b input pins u (machine terminal).

Lemma same_comparison b d G target input pins bits steps terminal rest y last :
  SplitAtMiss b d target bits steps terminal rest input pins y last ->
  Compared b G input pins terminal y last ->
  ChosenComparison b d G input pins bits terminal y last.
Proof.
  intros [Prefix _] (k & u & tail & Later & Result).
  exists k,u,tail. split; [exact Later|]. split; [|exact Result].
  exact (drive_more _ _ _ _ _ _ _ _ _ Prefix Later).
Qed.

Local Opaque ReadyAtEnter ReadyAtPins ReadyAtPresize ReadyAtNames FromFirstNames
  SplitAtCheckA SplitAtCapacity SplitAtPresize SplitAtNames SplitAtMiss
  FirstTraversalSuffix ChosenComparison Compared.

Theorem mapped_first_miss b d target base size ip pp sp input pins extra :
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
    ChosenComparison b d G input pins abiBits terminal y last.
Proof.
  intros Inputs High Bytes Separate G.
  destruct (mapped_presize b d target base size ip pp sp input pins extra
    Inputs High Bytes Separate) as [Source [bound ABI]].
  split; [exact Source|]. exists bound. intro abiBits.
  destruct (ABI abiBits) as
    (steps & terminal & rest & mid & u & v & w & a & s & t & more & out & p & r & tail & i & n &
      Limit & Run & Return & Driver & Ready & TraceA & Fields & TraceCap & Pins &
      Trace & Began & Reached & Here & Split & At & Remaining).
  pose proof Fields as [_ [_ [_ [Layout _]]]].
  destruct (reader_first_miss b d target base size ip pp sp input pins extra
    (fun y => forall bits, Compared b G input pins terminal y bits)
    abiBits steps terminal rest more a p r tail i n Inputs (proj1 Driver) Split
    Layout At Remaining) as (reader & parent & anon & x & y & last & Moves & PointY & Saved & Keep & Later).
  exists steps,terminal,rest,mid,u,v,w,a,s,t,more,out,p,r,tail,i,n,reader,parent,anon,x,y,last.
  split; [exact Limit|]. split; [exact Run|]. split; [exact Return|].
  split; [exact Driver|]. split; [exact Ready|]. split; [exact TraceA|].
  split; [exact Fields|]. split; [exact TraceCap|]. split; [exact Pins|].
  split; [exact Trace|]. split; [exact Began|]. split; [exact Reached|].
  split; [exact Here|]. split; [exact Split|]. split; [exact At|].
  split; [exact Remaining|]. split; [exact Moves|]. split; [exact PointY|].
  split; [exact Saved|]. split; [exact Keep|]. split; [exact Later|]. split.
  - exact (mapped_first_traversal b d target base size ip pp sp input pins extra a p r i n
      Inputs High Bytes Separate Layout Source At tail y last (mt_leg _ _ _ _ _ _ _ _ _ _ _ _ Moves)).
  - exact (same_comparison b d G target input pins abiBits steps terminal rest y last
      PointY (Later last)).
Qed.
End X64DriverNumericFirstMiss.
