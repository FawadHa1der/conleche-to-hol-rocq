(** The original external bound and bit stream through all three
    data-dependent updates, the RET and both CALLs. The ROM reader
    continuation stays at its original depth and on the actual state. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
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
  AguaL AguaCheckerTable.
Import X64Words X64 X64SetupStoreBytes X64TextImage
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
  AguaLCheckLoadedPresize AguaLCheckLoadedIntern AguaLCheckLoadedNames AguaLCheckLoadedReader.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverNumericPresize.

Definition namesCount input pins :=
  (presizeCount + presizeSteps input pins + 4 + 13)%nat.

Local Opaque presizeCount presizeSteps.
Lemma names_count input pins : 375428 <= Z.of_nat (namesCount input pins) <= 375524.
Proof.
  unfold namesCount. rewrite !Nat2Z.inj_add, presize_count.
  pose proof (presize_steps_bounds input pins). lia.
Qed.

Local Opaque checkerTable checkerText drive numericExecute totalRun
  internRun internEntryRun romNamesRun nanonFindRun checkResult
  firstTraversal firstReaderResult presized loaded walkContinuation walkNames.

Definition FromFirstNames b d G base size sp input pins (Q:state -> Prop) initial u v :=
    (forall k, checkResult input pins k =
      if 21375 <? Z.of_nat (Datatypes.S (Datatypes.S k))
      then walkContinuation input pins initial k else AguaL.Error AguaL.OutOfFuel) /\
    (forall k, firstTraversal input pins (Datatypes.S (Datatypes.S (Datatypes.S k))) =
      match firstReaderResult input pins k with
      | AguaL.Error e => AguaL.Error e
      | AguaL.Ok (values,m') =>
          if AguaL.bound (W 1) (AguaL.words m' (AguaL.tier0 128)) then
            singleton (walkNames (Datatypes.S (Datatypes.S k))
              (nameCursor values) (W 50) (W 2) (vectorStore m' (W 1) values))
          else AguaL.Error AguaL.OutOfBounds
      end) /\
    AtRomNames b G (presized input pins) v /\
    CallerKept (dmem (machine u)) v /\
    (forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q) /\
    romNamesRun b 14 (fun w =>
      AtRomName b G (presized input pins)
        (W 0) (W 51) (W 1) (afterRomNamesCall b) (machine v) w /\
      ToFirstFind b G (presized input pins) (fun x =>
        nanonFindRun b 42 (fun y => FirstMiss b G (presized input pins) x y /\
          (forall q, CodeOutside base size sp q -> dmem (machine y) q = dmem d q) /\ Q y) x) w) v.

Lemma continue_presize b d G base size sp input pins Q a p r i n more tail :
  at_presize b d G base size sp input pins Q a p ->
  drive (totalTick b) (presizeSteps input pins) p more = Some (r,tail) ->
  drive (internTick b) 4 r tail = Some (i,tail) ->
  drive (internEntryTick b) 13 i tail = Some (n,tail) ->
  FromFirstNames b d G base size sp input pins Q a i n.
Proof.
  intros [Source [Traversal Body]] D1 D2 D3.
  destruct (total_post_bits b (presizeSteps input pins) _ p Body more r tail D1) as [_ Call].
  destruct (intern_post_bits b 4 _ r Call tail i tail D2) as [_ [_ Entry]].
  split; [exact Source|]. split; [exact Traversal|].
  exact (intern_entry_post_bits b 13 _ i Entry tail n tail D3).
Qed.

Definition SplitAtNames b d target bits steps terminal rest input pins more p r tail i n :=
  Point b target (State d (W (1675062+b))) bits steps terminal rest
    (presizeCount+presizeSteps input pins)%nat r tail /\
  Point b target (State d (W (1675062+b))) bits steps terminal rest
    (presizeCount+presizeSteps input pins+4)%nat i tail /\
  Point b target (State d (W (1675062+b))) bits steps terminal rest
    (namesCount input pins) n tail /\
  drive numericExecute (presizeSteps input pins) p more = Some (r,tail) /\
  drive (totalTick b) (presizeSteps input pins) p more = Some (r,tail) /\
  SameSegment (internTick b) 4 r tail i /\
  SameSegment (internEntryTick b) 13 i tail n.

Local Opaque at_presize FromFirstNames.

Lemma reader_presize b d target base size ip pp sp input pins extra Q
    bits steps terminal rest more a t out p :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  pc terminal = target ->
  SplitAtPresize b d target bits steps terminal rest more t out p ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  LayoutOk G ->
  ReadyAtPresize b d G base size sp input pins a t p ->
  at_presize b d G base size sp input pins Q a p ->
  exists r tail i n,
    SplitAtNames b d target bits steps terminal rest input pins more p r tail i n /\
    ReadyAtNames b d G base size sp input pins a p r i n /\
    FromFirstNames b d G base size sp input pins Q a i n.
Proof.
  intros Inputs PC [_ [Previous _]] G Layout Ready Reader.
  pose proof Inputs as (Call & Size & _ & _ & Fits & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    Bytes & Placed & EntryBytes & EntryPlaced & _).
  assert (CallFits : PinFits b) by (unfold PinFits; unfold RomNamesFits in Fits; lia).
  assert (EntryFits : InternEntryFits b) by
    (unfold InternEntryFits; unfold RomNamesFits in Fits; lia).
  pose proof Ready as [Entry [_ [Bound [Safe [Image [Frame _]]]]]].
  pose proof (pe_distance _ _ _ _ _ _ Entry) as Distance.
  pose proof (presize_fuel _ _ _ _ (pe_at _ _ _ _ _ _ Entry)) as Fuel.
  pose proof (aligned_presize b G input pins (machine t) p Bound Layout eq_refl Safe
    Entry Image) as Body.
  destruct (advance_aligned _ _ _ _ _ _ _ _ _ _ _ _ _ PC Previous Body)
    as (r & tail & AtR & Numeric1 & Local1 & Post).
  pose proof (paired_after_return b d target base size ip pp sp input pins (machine p) r
    CallFits Call Size Bytes Placed Frame Distance Fuel Post) as Dispatch.
  destruct (advance_point _ _ _ _ _ _ _ _ _ _ _ _ _ PC AtR Dispatch)
    as (i & AtI & Numeric2 & Local2 & Called).
  destruct (paired_after_intern b d target base size ip pp sp input pins (machine p) r i
    EntryFits Call Size EntryBytes EntryPlaced Frame Distance Post Called) as [Keep Path].
  destruct (advance_point _ _ _ _ _ _ _ _ _ _ _ _ _ PC AtI Path)
    as (n & AtN & Numeric3 & Local3 & Names & Saved & Outside).
  exists r,tail,i,n. split.
  - split; [exact AtR|]. split; [exact AtI|]. split; [exact AtN|].
    split; [exact Numeric1|]. split; [exact Local1|].
    exact (conj (conj Numeric2 Local2) (conj Numeric3 Local3)).
  - split.
    + refine (names_ready b d target base size ip pp sp input pins extra a t p r i n
        Inputs Layout Ready Post Called Names Saved _).
      intros q Off. exact (eq_trans (Outside q (body_off_stack d target base size ip pp sp
        input pins q Call Size Off)) (Keep q Off)).
    + exact (continue_presize b d G base size sp input pins Q a p r i n more tail
        Reader Local1 Local2 Local3).
Qed.

Local Opaque ReadyAtEnter ReadyAtPins ReadyAtPresize ReadyAtNames
  SplitAtCheckA SplitAtCapacity SplitAtPresize SplitAtNames.

Theorem mapped_presize b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  InitialSource input pins /\
  exists bound, forall abiBits, exists steps terminal rest mid u v w a s t more out p r tail i n,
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
      (fun y => forall bits, Compared b G input pins terminal y bits) a i n.
Proof.
  intros Inputs High Bytes Separate G.
  destruct (mapped_pins b d target base size ip pp sp input pins extra
    Inputs High Bytes Separate) as [Source [bound ABI]].
  split; [exact Source|]. exists bound. intro abiBits.
  destruct (ABI abiBits) as
    (steps & terminal & rest & mid & u & v & w & a & s & t & more & out & p &
      Limit & Run & Return & Driver & Ready & TraceA & Fields & TraceCap & Pins &
      Trace & Began & Reached & Here & Later).
  pose proof Fields as [_ [_ [_ [Layout _]]]].
  destruct (reader_presize b d target base size ip pp sp input pins extra
    (fun y => forall bits, Compared b G input pins terminal y bits)
    abiBits steps terminal rest more a t out p Inputs (proj1 Driver)
    Trace Layout Here Later) as (r & tail & i & n & Split & At & Remaining).
  exists steps,terminal,rest,mid,u,v,w,a,s,t,more,out,p,r,tail,i,n.
  split; [exact Limit|]. split; [exact Run|]. split; [exact Return|].
  split; [exact Driver|]. split; [exact Ready|]. split; [exact TraceA|].
  split; [exact Fields|]. split; [exact TraceCap|]. split; [exact Pins|].
  split; [exact Trace|]. split; [exact Began|]. split; [exact Reached|].
  split; [exact Here|]. split; [exact Split|]. exact (conj At Remaining).
Qed.
End X64DriverNumericPresize.
