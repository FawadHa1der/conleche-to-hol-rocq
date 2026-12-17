(** Continue the bounded numeric drive and the custom reader to the
    first instruction of ca_f_check_a. All three local segments use
    the very same suffix as the one at ca_enter. Earlier ABI terminals
    are classified in the same [Cut] as before. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64DeclineBytes X64DriverEntryBytes
  X64SetupStoreBytes X64SetupTailBytes X64CheckerTrampoline X64EnterPrologueBytes
  X64CheckerCallBytes X64CheckerCallInput X64CheckerCodeFrame X64CheckerDispatch
  X64CheckModeBytes X64CheckModeFrame X64CheckModeInput X64CheckModeRun X64CheckModeEntry
  X64CheckACapBytes X64CheckACapInput X64DriverCapCall X64CapBodyBytes X64CheckAPinBytes
  X64PinLoopRun X64RomNamesBytes X64DriverRomBlock X64ExecutionBound X64NumericExecution
  X64TextImage X64DriverCheckAComparison X64StoreNumericImage X64StoreNumericSplit
  X64ReaderAfterGuard X64ReaderAfterStores X64DriverCheckAEnter
  X64MatchedSegment X64EnterNumeric X64ModeNumeric
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiGlobalCell
  AguaLAbiInitialHeap AguaLAbiModeSetup AguaLEntryIncomingABI AguaLTrampolineInput
  AguaLTrampolineSetupInput AguaLTrampolineEntering AguaLCheckerImage
  AguaLInitialReaderAbi AguaLNumericChecker AguaLCheckerABIResult
  AguaL AguaCheckerTable AguaCheckerInlinedPart005.
Import ListNotations X64Words X64 X64Memory X64DeclineBytes X64DriverEntryBytes
  X64SetupStoreBytes X64SetupTailBytes X64CheckerTrampoline X64EnterPrologueBytes
  X64CheckerCallBytes X64CheckerCallInput X64CheckerCodeFrame X64CheckerDispatch
  X64CheckModeBytes X64CheckModeFrame X64CheckModeInput X64CheckModeRun X64CheckModeEntry
  X64CheckACapBytes X64CheckACapInput X64DriverCapCall X64CapBodyBytes X64CheckAPinBytes
  X64PinLoopRun X64RomNamesBytes X64DriverRomBlock X64ExecutionBound X64NumericExecution
  X64TextImage X64DriverCheckAComparison X64StoreNumericImage X64StoreNumericSplit
  X64ReaderAfterGuard X64ReaderAfterStores X64DriverCheckAEnter
  X64MatchedSegment X64EnterNumeric X64ModeNumeric
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiGlobalCell
  AguaLAbiInitialHeap AguaLAbiModeSetup AguaLEntryIncomingABI AguaLTrampolineInput
  AguaLTrampolineSetupInput AguaLTrampolineEntering AguaLCheckerImage
  AguaLInitialReaderAbi AguaLNumericChecker AguaLCheckerABIResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverNumericCheckA.

Definition checkACount := (enterCount + 12 + 3 + 14)%nat.
Lemma check_a_count : checkACount = 10957%nat.
Proof. unfold checkACount. rewrite enter_count. vm_compute. reflexivity. Qed.

Local Opaque checkerTable initialHeap AguaCheckerInlinedFn0173 setupInput
  numericExecute drive enterCount at_presize prologueRun callRun checkModeRun
  capRun bodyRun pinRun loopSteps Lockstep.

Definition modeHeap input pins := AguaL.setGlobal (initialHeap checkerTable input pins) 8 (W 3).
Definition AtBurn b G sp ready m v :=
  pc v = burnPC b /\ machine v = setupInput G 0 ready /\
  Entered G AguaCheckerInlinedFn0173 [] sp ready (imagePC b 55) m (machine v).

Lemma to_burn b d target base size ip pp sp input pins extra u :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReadyAtEnter b d target G sp input pins u ->
  EnterPath b 12 (AtBurn b G sp (machine u) (modeHeap input pins)) u.
Proof.
  destruct u as [ready here].
  intros (Call & Size & _ & _ & Fits & _) G [At [_ [Input [Memory [Image [Place _]]]]]].
  cbn [pc] in At. subst here. cbn [machine] in Input, Memory, Image |- *.
  assert (Range : PrologueFits b) by (unfold RomNamesFits in Fits; unfold PrologueFits; lia).
  pose proof (checker_trampoline_layout d target base size ip pp sp input pins Call Size) as Layout.
  eapply matched_setup with (G := G) (sp := sp) (target := imagePC b 55);
    [exact Range|exact Image|exact Place|exact Layout|
     exact (checker_trampoline_args base ip (List.length input) pp (List.length pins))|exact Input|].
  intros _. split; [exact (burn_address b)|]. split; [reflexivity|].
  destruct (@setup_input_preserves G 0 [] sp (imagePC b 55) ready (modeHeap input pins)
    Layout (input_count Input) Input Memory) as [Heap [Saves _]].
  destruct (@setup_input_values G 0 [] sp (imagePC b 55) ready Input)
    as [BP [Table [Fuel [Stack _]]]].
  constructor; [exact Heap|exact Saves|exact BP|exact Table|exact Fuel|exact Stack|].
  unfold EntryArgsReady. rewrite dispatch_arity. intros [|j] r Impossible; discriminate.
Qed.

Lemma to_check b d target base size ip pp sp input pins extra u v :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReadyAtEnter b d target G sp input pins u ->
  AtBurn b G sp (machine u) (modeHeap input pins) v ->
  CallPath b 3 (Dispatched b G sp (machine u) (modeHeap input pins) (machine v)) v.
Proof.
  destruct v as [before here].
  intros (Call & Size & _ & _ & Fits & _) G [_ [Mode [Input [_ [_ [_ Loaded]]]]]]
    [At [Actual Entry]].
  cbn [pc] in At. subst here. cbn [machine] in Actual, Entry |- *.
  assert (Range : DispatchFits b) by (unfold RomNamesFits in Fits; unfold DispatchFits; lia).
  pose proof (checker_trampoline_layout d target base size ip pp sp input pins Call Size) as Layout.
  pose proof (abi_stack_call_room checkerTable base ip (List.length input) pp (List.length pins))
    as Room.
  rewrite <- Actual in Loaded.
  apply matched_call; [exact Range|exact Loaded| | |].
  - rewrite (mode_entered_fuel checkerTable (abiGlobalOffset checkerTable 8) (W 3)
      (called b d target) G AguaCheckerInlinedFn0173 [] sp (machine u) (imagePC b 55)
      (modeHeap input pins) before Mode Entry). lia.
  - exact (entered_call_owned G AguaCheckerInlinedFn0173 [] sp (machine u) (imagePC b 55)
      (modeHeap input pins) before Layout Room Entry).
  - split.
    + exact (checker_call_fields b checkerTable (abiGlobalOffset checkerTable 8) (W 3)
        (called b d target) G AguaCheckerInlinedFn0173 sp (machine u) (imagePC b 55)
        (modeHeap input pins) before Layout Room dispatch_arity Input Mode Entry).
    + exact (dispatch_addresses b Range).
Qed.

Lemma to_check_a b d target base size ip pp sp input pins extra u v w :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  let m := modeHeap input pins in
  ReadyAtEnter b d target G sp input pins u ->
  AtBurn b G sp (machine u) m v ->
  Dispatched b G sp (machine u) m (machine v) w ->
  ModePath b 14 (AtCheckA b G sp (machine u) m (machine w)) w.
Proof.
  destruct w as [current here].
  intros (Call & Size & _ & _ & Fits & _ & _ & _ & _ & _ & _ & _ & Loaded & Outside & _)
    G m [_ [Mode _]] [_ [Actual Entry]] Dispatch.
  assert (At : here = checkPC b) by exact (check_pc _ _ _ _ _ _ _ _ _ (proj1 Dispatch)).
  subst here. cbn [machine].
  assert (Range : CheckModeFits b) by (unfold RomNamesFits in Fits; unfold CheckModeFits; lia).
  destruct (dispatched_mode_inputs b sp (machine u) (machine v) (State current (checkPC b))
    base ip pp input pins Dispatch) as [Input [Space Fuel]].
  assert (Image : CheckModeImage b (dmem current)).
  { eapply mode_image_preserved; [exact Loaded|exact Outside|].
    intros q Apart. exact (dispatch_code_frame b d target base size ip pp sp input pins
      (machine u) AguaCheckerInlinedFn0173 m (machine v) (State current (checkPC b)) q
      Call Size Mode Actual Entry (proj1 Dispatch) Apart). }
  eapply matched_mode_three with (limit := address (stackLow G));
    [exact Range|exact Image|exact Input|].
  exact (check_a_results b G sp (machine u) m (machine v) (State current (checkPC b))
    _ Range eq_refl Dispatch Space
    (check_a_fields b current (address (stackLow G)) (mode3_fuel _ _ Input))).
Qed.

Definition FromCheckA b d G base size sp input pins Q initial :=
  capRun b 9 (bodyRun b 968 (pinRun b 7 (pinRun b loopSteps
    (at_presize b d G base size sp input pins Q initial)))) initial.

Lemma continue_reader b d G base size sp input pins Q u v w a mid :
  FromEnter b d G base size sp input pins Q u ->
  drive prologueTick 12 u mid = Some (v,mid) ->
  drive (callTick b) 3 v mid = Some (w,mid) ->
  drive (modeTick b) 14 w mid = Some (a,mid) ->
  FromCheckA b d G base size sp input pins Q a.
Proof.
  intros Path Enter Call Mode.
  pose proof (enter_post 12 _ u Path mid v mid Enter) as Burn.
  pose proof (call_post_bits b 3 _ v Burn mid w mid Call) as Check.
  exact (mode_post_bits b 14 _ w Check mid a mid Mode).
Qed.

Definition SameSegment tick n s mid t :=
  drive numericExecute n s mid = Some (t,mid) /\ drive tick n s mid = Some (t,mid).

Definition SplitAtCheckA b d target bits steps terminal rest mid u v w a :=
  Point b target (State d (W (1675062+b))) bits steps terminal rest checkACount a mid /\
  SameSegment prologueTick 12 u mid v /\
  SameSegment (callTick b) 3 v mid w /\
  SameSegment (modeTick b) 14 w mid a.

Definition ReadyAtCheckA b G sp input pins u v w a :=
  let m := modeHeap input pins in
  AtBurn b G sp (machine u) m v /\
  Dispatched b G sp (machine u) m (machine v) w /\
  AtCheckA b G sp (machine u) m (machine w) a /\
  LayoutOk G /\ CapOffStack b G /\ CapImage b (dmem (machine a)).

Lemma reader_check_a b d target base size ip pp sp input pins extra Q
    bits steps terminal rest mid u :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  pc terminal = target ->
  SplitAtEnter b d target bits steps terminal rest mid u ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReadyAtEnter b d target G sp input pins u ->
  FromEnter b d G base size sp input pins Q u ->
  exists v w a,
    SplitAtCheckA b d target bits steps terminal rest mid u v w a /\
    ReadyAtCheckA b G sp input pins u v w a /\
    FromCheckA b d G base size sp input pins Q a.
Proof.
  intros Inputs PC [Trace [_ [_ Earlier]]] G Ready Reader.
  assert (Start : Point b target (State d (W (1675062+b))) bits steps terminal rest enterCount u mid)
    by exact (conj Trace Earlier).
  pose proof (to_burn b d target base size ip pp sp input pins extra u Inputs Ready) as Enter.
  destruct (advance_point _ _ _ _ _ _ _ _ _ _ _ _ _ PC Start Enter)
    as (v & Before & Numeric1 & Local1 & Burn).
  pose proof (to_check b d target base size ip pp sp input pins extra u v Inputs Ready Burn)
    as Call.
  destruct (advance_point _ _ _ _ _ _ _ _ _ _ _ _ _ PC Before Call)
    as (w & Check & Numeric2 & Local2 & Dispatch).
  pose proof (to_check_a b d target base size ip pp sp input pins extra u v w
    Inputs Ready Burn Dispatch) as Mode.
  destruct (advance_point _ _ _ _ _ _ _ _ _ _ _ _ _ PC Check Mode)
    as (a & Last & Numeric3 & Local3 & Selected).
  exists v,w,a. split.
  - split; [exact Last|]. split; [exact (conj Numeric1 Local1)|].
    split; [exact (conj Numeric2 Local2)|exact (conj Numeric3 Local3)].
  - split.
    + split; [exact Burn|]. split; [exact Dispatch|]. split; [exact Selected|].
      destruct Inputs as (Entry & Size & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
        Image & Place & _).
      split; [exact (checker_trampoline_layout d target base size ip pp sp input pins Entry Size)|].
      split; [exact (cap_stack_separation b d target base size ip pp sp input pins Entry Size Place)|].
      exact (cap_image_before_call b d target base size ip pp sp input pins
        (machine u) (machine v) w a Entry Size (proj1 (proj2 Ready)) Image Place
        (proj1 (proj2 Burn)) (proj2 (proj2 Burn)) Dispatch Selected).
    + exact (continue_reader b d G base size sp input pins Q u v w a mid
        Reader Local1 Local2 Local3).
Qed.

Local Opaque SplitAtCheckA ReadyAtCheckA SplitAtEnter ReadyAtEnter FromEnter FromCheckA
  checkerText.

Theorem mapped_check_a b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  InitialSource input pins /\
  exists bound, forall abiBits, exists steps terminal rest mid u v w a,
    (steps <= bound)%nat /\
    drive numericExecute steps (State d (W (1675062 + b))) abiBits = Some (terminal,rest) /\
    CheckerReturn b base size ip pp sp input pins d target terminal /\
    DriverOutcome d target input pins terminal /\
    SplitAtEnter b d target abiBits steps terminal rest mid u /\
    ReadyAtEnter b d target G sp input pins u /\
    SplitAtCheckA b d target abiBits steps terminal rest mid u v w a /\
    ReadyAtCheckA b G sp input pins u v w a /\
    FromCheckA b d G base size sp input pins
      (fun y => forall bits, Compared b G input pins terminal y bits) a.
Proof.
  intros Inputs High Bytes Separate G.
  destruct (mapped_enter b d target base size ip pp sp input pins extra
    Inputs High Bytes Separate) as [Source [bound ABI]].
  split; [exact Source|]. exists bound. intro abiBits.
  destruct (ABI abiBits) as
    (steps & terminal & rest & mid & u & Limit & Run & Return & Driver & _ & Entry & _ & Ready & Later).
  destruct (reader_check_a b d target base size ip pp sp input pins extra
    (fun y => forall bits, Compared b G input pins terminal y bits)
    abiBits steps terminal rest mid u Inputs (proj1 Driver) Entry Ready Later)
    as (v & w & a & Trace & AllFields & Remaining).
  exists steps,terminal,rest,mid,u,v,w,a.
  split; [exact Limit|]. split; [exact Run|]. split; [exact Return|].
  split; [exact Driver|]. split; [exact Entry|]. split; [exact Ready|].
  split; [exact Trace|]. exact (conj AllFields Remaining).
Qed.
End X64DriverNumericCheckA.
