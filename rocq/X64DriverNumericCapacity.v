(** Continue the same bounded external run through the successful
    capacity check. Both drives consume the same real AF choices. The
    represented source execution takes the actual argument and result
    registers, with the unresolved continuation at its original depth. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64TextImage
  X64CheckModeEntry X64CheckACapBytes X64CheckACapInput X64CapBodyBytes
  X64CapGroupRun X64CapEpilogue X64CapELF X64DriverCapReturn
  X64CheckAPinBytes X64CheckAPinStart X64PinFrame X64DriverPinStart X64PinLoopRun
  X64RomNamesBytes X64DriverRomBlock X64ExecutionBound X64NumericExecution X64MainMoves
  X64AlignedPrefix X64StoreNumericSplit X64MatchedSegment X64ReaderAfterGuard
  X64ReaderAfterStores X64DriverCheckAComparison X64DriverNumericCheckA
  X64CapNumericCall X64CapNumericSeries X64CapNumericReturn
  AguaLPhysicalLayout AguaLAbiLayout AguaLCheckerImage AguaLInitialReaderAbi
  AguaLNumericChecker AguaLCheckerABIResult AguaLModeDispatch AguaLCheckModeProgram
  AguaL AguaCheckerTable AguaCheckerInlinedProgram.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64TextImage
  X64CheckModeEntry X64CheckACapBytes X64CheckACapInput X64CapBodyBytes
  X64CapGroupRun X64CapEpilogue X64CapELF X64DriverCapReturn
  X64CheckAPinBytes X64CheckAPinStart X64PinFrame X64DriverPinStart X64PinLoopRun
  X64RomNamesBytes X64DriverRomBlock X64ExecutionBound X64NumericExecution X64MainMoves
  X64AlignedPrefix X64StoreNumericSplit X64MatchedSegment X64ReaderAfterGuard
  X64ReaderAfterStores X64DriverCheckAComparison X64DriverNumericCheckA
  X64CapNumericCall X64CapNumericSeries X64CapNumericReturn
  AguaLPhysicalLayout AguaLAbiLayout AguaLCheckerImage AguaLInitialReaderAbi
  AguaLNumericChecker AguaLCheckerABIResult AguaLModeDispatch AguaLCheckModeProgram.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverNumericCapacity.

Definition capacityCount := (checkACount + 9 + 968)%nat.
Lemma capacity_count : capacityCount = 11934%nat.
Proof. unfold capacityCount. rewrite check_a_count. vm_compute. reflexivity. Qed.

Local Opaque checkerTable AguaCheckerInlinedProgram checkAAfterCap checkerText
  checkACount numericExecute drive capBodyBytes capELFOctets
  capRun bodyRun pinRun loopSteps at_presize Aligned.

(** General form for segments that can consume undefined-flag bits. *)
Theorem advance_aligned tick b target initial bits steps terminal rest n s mid m Q :
  pc terminal = target -> Point b target initial bits steps terminal rest n s mid ->
  Aligned tick (InText b) m Q s ->
  exists t more, Point b target initial bits steps terminal rest (n+m)%nat t more /\
    drive numericExecute m s mid = Some (t,more) /\
    drive tick m s mid = Some (t,more) /\ Q t.
Proof.
  intros PC [Previous Remaining] Path.
  destruct (aligned_drive tick (InText b) m Q s Path mid)
    as (t & more & Numeric & LocalRun & Post).
  exists t,more. split; [|exact (conj Numeric (conj LocalRun Post))].
  split; [exact (drive_more _ _ _ _ _ _ _ _ _ Previous Numeric)|].
  exact (extend_cut tick (InText b) n m Q s mid t more b target steps terminal rest
    Path (fun _ H => H) Numeric PC Remaining).
Qed.

Definition CapacitySource m a t :=
  (forall fuel, AguaL.run AguaCheckerInlinedProgram fuel "cap_check" [] m =
    match fuel with
    | O => AguaL.Error AguaL.OutOfFuel
    | Datatypes.S _ => AguaL.Ok ([regs (machine t) RAX],m)
    end) /\
  (forall fuel, AguaL.run AguaCheckerInlinedProgram fuel "check" [] m =
    match fuel with
    | O => AguaL.Error AguaL.OutOfFuel
    | Datatypes.S O => AguaL.Error AguaL.OutOfFuel
    | Datatypes.S (Datatypes.S O) => AguaL.Error AguaL.OutOfFuel
    | Datatypes.S (Datatypes.S (Datatypes.S k)) =>
      AguaL.mapResult firstResult
        (checkAAfterCap (regs (machine a) RDI) (Datatypes.S k)
          (AguaL.Ok ([regs (machine t) RAX],m)))
    end).

Lemma capacity_source b G sp ready m before a origin t :
  AtCheckA b G sp ready m before a ->
  CapReturned origin (afterCapCall b) t ->
  (forall fuel, AguaL.run AguaCheckerInlinedProgram (Datatypes.S fuel) "cap_check" [] m =
    AguaL.Ok ([W 0],m)) ->
  CapacitySource m a t.
Proof.
  intros Entry Return Source. unfold CapacitySource.
  rewrite (returned_zero _ _ _ Return). split.
  - intros [|fuel]; [rewrite run_cap_check; reflexivity|exact (Source fuel)].
  - intro fuel. rewrite (at_check_a_run b G sp ready m before a fuel Entry).
    destruct fuel as [|[|[|k]]]; [reflexivity|reflexivity|reflexivity|].
    now rewrite (Source k).
Qed.

Definition FromCapacity b d G base size sp input pins Q a :=
  pinRun b 7 (pinRun b loopSteps (at_presize b d G base size sp input pins Q a)).

Lemma continue_capacity b d G base size sp input pins Q a s t mid more :
  FromCheckA b d G base size sp input pins Q a ->
  drive (capTick b) 9 a mid = Some (s,mid) ->
  drive (bodyTick b) 968 s mid = Some (t,more) ->
  FromCapacity b d G base size sp input pins Q a t.
Proof.
  intros Reader Call Body.
  pose proof (cap_post_bits b 9 _ a Reader mid s mid Call) as Later.
  exact (body_post_bits b 968 _ s Later mid t more Body).
Qed.

Lemma cap_entry_path b d target base size ip pp sp input pins extra u v w a :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReadyAtCheckA b G sp input pins u v w a ->
  CapPath b 9 (AtCapCheck b G (modeHeap input pins) (machine a)) a.
Proof.
  intros (_ & _ & _ & _ & Fits & _) G [_ [_ [Entry [Layout [Apart Code]]]]].
  eapply matched_cap_call; [|exact Layout|exact Entry|exact Code|exact Apart].
  unfold RomNamesFits in Fits. unfold CapFits. lia.
Qed.

Lemma capacity_path b d target base size ip pp sp input pins extra u v w a s :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  let m := modeHeap input pins in
  ReadyAtEnter b d target G sp input pins u ->
  ReadyAtCheckA b G sp input pins u v w a ->
  AtCapCheck b G m (machine a) s ->
  BodyTrace b 968 (CapReturned (machine s) (afterCapCall b)) s /\
  (forall fuel, AguaL.run AguaCheckerInlinedProgram (Datatypes.S fuel) "cap_check" [] m =
    AguaL.Ok ([W 0],m)) /\
  PinOffStack b G /\ PinImage b (dmem (machine s)).
Proof.
  intros (Call & Size & _ & _ & Fits & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    Body & Place & Pins & PinPlace & _) G m [_ [Mode _]]
    [[_ [Before Entry]] [Dispatch [At _]]] Cap.
  assert (Range : CapFits b) by (unfold RomNamesFits in Fits; unfold CapFits; lia).
  rewrite cap_body_bytes in Body.
  pose proof (cap_image_in_body b d target base size ip pp sp input pins
    (machine u) (machine v) w a s Call Size Mode Body Place Before Entry Dispatch At Cap) as Bytes.
  destruct (matched_cap_return b G input pins (machine a) s Range eq_refl Cap Bytes)
    as [Trace Source].
  split; [exact Trace|]. split; [exact Source|].
  split; [exact (pin_off_stack b d target base size ip pp sp input pins Call Size PinPlace)|].
  exact (pin_image_in_body b d target base size ip pp sp input pins
    (machine u) (machine v) w a s Call Size Mode Pins PinPlace Before Entry Dispatch At Cap).
Qed.

Definition SplitAtCapacity b d target bits steps terminal rest mid a s t more :=
  Point b target (State d (W (1675062+b))) bits steps terminal rest capacityCount t more /\
  SameSegment (capTick b) 9 a mid s /\
  drive numericExecute 968 s mid = Some (t,more) /\
  drive (bodyTick b) 968 s mid = Some (t,more).

Definition ReadyAtPins b G input pins a s t :=
  let m := modeHeap input pins in
  AtCapCheck b G m (machine a) s /\
  CapReturned (machine s) (afterCapCall b) t /\
  CapacitySource m a t /\
  pc t = afterCapCall b /\ PinFrame G m (machine t) /\
  PinOffStack b G /\ PinImage b (dmem (machine t)).

Lemma reader_capacity b d target base size ip pp sp input pins extra Q
    bits steps terminal rest mid u v w a :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  pc terminal = target ->
  SplitAtCheckA b d target bits steps terminal rest mid u v w a ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReadyAtEnter b d target G sp input pins u ->
  ReadyAtCheckA b G sp input pins u v w a ->
  FromCheckA b d G base size sp input pins Q a ->
  exists s t more,
    SplitAtCapacity b d target bits steps terminal rest mid a s t more /\
    ReadyAtPins b G input pins a s t /\
    FromCapacity b d G base size sp input pins Q a t.
Proof.
  intros Inputs PC [Start _] G Ready Fields Reader.
  pose proof (cap_entry_path b d target base size ip pp sp input pins extra u v w a
    Inputs Fields) as Enter.
  destruct (advance_point _ _ _ _ _ _ _ _ _ _ _ _ _ PC Start Enter)
    as (s & Inside & Numeric1 & Local1 & Cap).
  destruct (capacity_path b d target base size ip pp sp input pins extra u v w a s
    Inputs Ready Fields Cap) as (Body & Source & Apart & Code).
  destruct (advance_aligned _ _ _ _ _ _ _ _ _ _ _ _ _ PC Inside Body)
    as (t & more & Last & Numeric2 & Local2 & Return).
  exists s,t,more. split.
  - split.
    + exact Last.
    + split; [exact (conj Numeric1 Local1)|exact (conj Numeric2 Local2)].
  - split.
    + destruct Fields as [_ [_ [Entry [Layout _]]]].
      split; [exact Cap|]. split; [exact Return|].
      split; [exact (capacity_source _ _ _ _ _ _ _ _ _ Entry Return Source)|].
      destruct (pin_return_frame _ _ _ _ _ _ _ _ _ Layout Entry Cap Return)
        as [At Frame].
      split; [exact At|]. split; [exact Frame|]. split; [exact Apart|].
      rewrite (same_memory _ _ (returned_frame _ _ _ Return)). exact Code.
    + exact (continue_capacity b d G base size sp input pins Q a s t mid more
        Reader Local1 Local2).
Qed.

Local Opaque ReadyAtEnter ReadyAtCheckA ReadyAtPins SplitAtCheckA SplitAtCapacity
  FromCheckA FromCapacity.

Theorem mapped_capacity b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  InitialSource input pins /\
  exists bound, forall abiBits, exists steps terminal rest mid u v w a s t more,
    (steps <= bound)%nat /\
    drive numericExecute steps (State d (W (1675062 + b))) abiBits = Some (terminal,rest) /\
    CheckerReturn b base size ip pp sp input pins d target terminal /\
    DriverOutcome d target input pins terminal /\
    ReadyAtEnter b d target G sp input pins u /\
    SplitAtCheckA b d target abiBits steps terminal rest mid u v w a /\
    ReadyAtCheckA b G sp input pins u v w a /\
    SplitAtCapacity b d target abiBits steps terminal rest mid a s t more /\
    ReadyAtPins b G input pins a s t /\
    FromCapacity b d G base size sp input pins
      (fun y => forall bits, Compared b G input pins terminal y bits) a t.
Proof.
  intros Inputs High Bytes Separate G.
  destruct (mapped_check_a b d target base size ip pp sp input pins extra
    Inputs High Bytes Separate) as [Source [bound ABI]].
  split; [exact Source|]. exists bound. intro abiBits.
  destruct (ABI abiBits) as
    (steps & terminal & rest & mid & u & v & w & a & Limit & Run & Return & Driver & _ &
     Ready & At & Fields & Later).
  destruct (reader_capacity b d target base size ip pp sp input pins extra
    (fun y => forall bits, Compared b G input pins terminal y bits)
    abiBits steps terminal rest mid u v w a Inputs (proj1 Driver) At Ready Fields Later)
    as (s & t & more & Trace & Pins & Remaining).
  exists steps,terminal,rest,mid,u,v,w,a,s,t,more.
  split; [exact Limit|]. split; [exact Run|]. split; [exact Return|].
  split; [exact Driver|]. split; [exact Ready|]. split; [exact At|].
  split; [exact Fields|]. split; [exact Trace|]. exact (conj Pins Remaining).
Qed.
End X64DriverNumericCapacity.
