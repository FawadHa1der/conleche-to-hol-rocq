(** Retain the three earlier endpoints and add the physical compiler
    witness on the same stream. Compare the two check_a exits directly.
    Plain errors and aborted zero can have the same reply code, so no
    equality of error handler addresses is assumed. *)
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
  AguaLStatementContract AguaLStatementPost
  X64RomNamesLoop X64RomNamesRemaining X64NstrPush
  AguaL AguaCheckerTable AguaCheckerCompleteDriverExecution.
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
  AguaLStatementContract AguaLStatementPost
  X64RomNamesLoop X64RomNamesRemaining X64NstrPush.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverNumericAligned.
Local Opaque drive numericExecute checkerTable checkerText checkACount missCount
  Ordered checkOriginal checkerDriverFirst Precise Routed Forward.

Definition Handler b s err :=
  (pc s = W (b + 1763547) /\ PlainError err) \/
  (pc s = W (b + 1763554) /\ err = AguaL.Aborted (regs (machine s) RBX)).

Definition Paired b G input pins s c :=
  pc s = exhaustedPC b \/ pc c = exhaustedPC b \/
  (exists m,
    ValueExit b G input pins m s /\ Normal b G input pins m c /\
    regs (machine s) RAX = regs (machine c) RAX) \/
  (exists err,
    err <> AguaL.OutOfFuel /\ checkerDriverFirst input pins = AguaL.Error err /\
    checkOriginal input pins = AguaL.Error err /\ Handler b s err /\ Handler b c err).

Lemma compare_returns b G input pins s c :
  Classified b G input pins s ->
  (X64DriverCheckAReturn.Stopped b input pins c \/ exists m, Normal b G input pins m c) ->
  Paired b G input pins s c.
Proof.
  intros [[m Win]|[Stop [Empty|Exact]]] Cases.
  - pose proof (proj2 (ve_both _ _ _ _ _ _ Win)) as Value.
    destruct Cases as [[Resource|(err & _ & _ & _ & Error)]|[h Done]].
    + right. left. exact Resource.
    + rewrite Value in Error. discriminate Error.
    + pose proof (proj2 (nr_source _ _ _ _ _ _ Done)) as Other.
      rewrite Value in Other. injection Other as Equal Memory. subst h.
      right. right. left. exists m. exact (conj Win (conj Done Equal)).
  - left. exact Empty.
  - destruct Stop as [Resource|(err & Live & Why & _ & Error)].
    + left. exact Resource.
    + destruct Cases as [[Empty|(next & _ & How & _ & Error')]|[h Done]].
      * right. left. exact Empty.
      * rewrite Error in Error'. injection Error' as Same. subst next.
        right. right. right. exists err.
        exact (conj Live (conj (eq_trans Exact Error) (conj Error (conj Why How)))).
      * pose proof (proj2 (nr_source _ _ _ _ _ _ Done)) as Value.
        rewrite Error in Value. discriminate Value.
Qed.

Definition JointReply b d target base size ip pp sp input pins bits steps terminal rest a y last :=
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  exists k s tail n f j c cs,
    drive numericExecute (checkACount+k) (currentStart b d) bits = Some (s,tail) /\
    GPost G (stackHigh G) (machine a) (machine s) /\
    Precise b G base sp input pins d target s /\
    drive numericExecute (checkACount+k+n) (currentStart b d) bits = Some (f,tail) /\
    Routed b base size ip pp sp input pins d target f /\
    drive numericExecute j y last = Some (c,cs) /\
    drive numericExecute (missCount input pins+j) (currentStart b d) bits = Some (c,cs) /\
    (X64DriverCheckAReturn.Stopped b input pins c \/ exists m, Normal b G input pins m c) /\
    Agreement b input pins c (machine terminal) /\
    Paired b G input pins s c /\
    Ordered (checkACount+k)%nat s tail (missCount input pins+j)%nat c cs /\
    Ordered (checkACount+k+n)%nat f tail steps terminal rest /\
    ((missCount input pins+j = checkACount+k)%nat ->
       c = s /\ cs = tail /\
       GPost G (stackHigh G) (machine a) (machine c) /\
       Forward b G base sp input pins d target c).

Theorem compare_chosen b d target base size ip pp sp input pins bits steps terminal rest a mid y last :
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  drive numericExecute steps (currentStart b d) bits = Some (terminal,rest) ->
  AlignedReply b d target base size ip pp sp input pins bits a mid ->
  OrderedComparison b d G target input pins bits steps terminal rest y last ->
  JointReply b d target base size ip pp sp input pins bits steps terminal rest a y last.
Proof.
  intros G Whole (limit & _ & k & s & tail & n & f &
      _ & _ & Body & _ & Frame & Exit & Why & _ & _ & Answer & Route & Compare)
    (j & c & cs & SinceMiss & All & Outcome & Same & _).
  destruct (Compare (missCount input pins+j)%nat c cs All) as [Order [_ Transfer]].
  exists k,s,tail,n,f,j,c,cs.
  split; [exact Body|]. split; [exact Frame|]. split; [exact Why|].
  split; [exact Answer|]. split; [exact Route|]. split; [exact SinceMiss|].
  split; [exact All|]. split; [exact Outcome|]. split; [exact Same|].
  split; [exact (compare_returns b G input pins s c Exit Outcome)|].
  split; [exact Order|]. split; [exact (proj1 (proj2 (Compare steps terminal rest Whole)))|].
  exact Transfer.
Qed.

Local Opaque SharedEndpoints AlignedReply JointReply FirstTraversalSuffix ChosenComparison
  SplitAtMiss OrderedComparison.
Theorem mapped_aligned b d target base size ip pp sp input pins extra :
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
    SharedEndpoints b d G input pins abiBits steps terminal rest n tail y last /\
    AlignedReply b d target base size ip pp sp input pins abiBits a mid /\
    JointReply b d target base size ip pp sp input pins abiBits steps terminal rest a y last.
Proof.
  intros Inputs High Bytes Separate G.
  destruct (mapped_order b d target base size ip pp sp input pins extra
    Inputs High Bytes Separate) as [Source [bound ABI]].
  split; [exact Source|]. exists bound. intro abiBits.
  destruct (ABI abiBits) as
    (steps & terminal & rest & mid & u & v & w & a & s & t & more & out & p & r & tail & i & n &
      reader & parent & anon & x & y & last &
      Limit & Run & Return & Driver & Ready & TraceA & Fields & TraceCap & Pins & Trace &
      Began & Reached & Here & Split & At & Remaining & Moves &
      PointY & Saved & Keep & Later & Traversal & Chosen & Order & Shared).
  exists steps,terminal,rest,mid,u,v,w,a,s,t,more,out,p,r,tail,i,n,reader,parent,anon,x,y,last.
  split; [exact Limit|]. split; [exact Run|]. split; [exact Return|].
  split; [exact Driver|]. split; [exact Ready|]. split; [exact TraceA|].
  split; [exact Fields|]. split; [exact TraceCap|]. split; [exact Pins|].
  split; [exact Trace|]. split; [exact Began|]. split; [exact Reached|].
  split; [exact Here|]. split; [exact Split|]. split; [exact At|].
  split; [exact Remaining|]. split; [exact Moves|]. split; [exact PointY|].
  split; [exact Saved|]. split; [exact Keep|]. split; [exact Later|].
  split; [exact Traversal|]. split; [exact Chosen|].
  split; [exact Order|]. split; [exact Shared|].
  pose proof (same_stream_reply b d target base size ip pp sp input pins extra abiBits
    steps terminal rest mid u v w a Inputs High Bytes Separate Ready TraceA Fields) as Reply.
  split; [exact Reply|].
  exact (compare_chosen b d target base size ip pp sp input pins abiBits
    steps terminal rest a mid y last Run Reply Order).
Qed.
End X64DriverNumericAligned.
