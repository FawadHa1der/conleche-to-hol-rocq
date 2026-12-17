(** Carry the ABI drive from cap_check through the compared pin prefix.
    The length test, every iteration and the presize CALL consume no
    undefined choices.  The prefix cut still allows an earlier terminal
    PC in the loaded text. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64CheckModeFrame X64CheckAPinBytes X64CheckAPinStart X64PinLoopFrame
  X64PinLoopRun X64PinLoopExit X64PinObservation X64DriverPinStart
  X64PinNumericBytes X64PinNumericStart X64PinNumericLoop
  X64PresizeBytes X64PresizeBodyBytes X64PresizeFrame X64PresizeState
  X64DriverPresize X64RomNamesBytes X64DriverRomBlock
  X64RomPairFrame X64CheckAOuter X64CheckASaved
  X64ExecutionBound X64NumericExecution X64StoreNumericSplit X64MatchedSegment
  X64ReaderAfterGuard X64ReaderAfterStores X64DriverCheckAComparison
  X64DriverNumericCheckA X64DriverNumericCapacity
  AguaL AguaLPhysicalLayout AguaLAbiLayout AguaLCheckerImage AguaLInitialReaderAbi
  AguaLNumericChecker AguaLCheckerABIResult AguaLCheckLoadedCapacity
  AguaLCheckLoadedPins AguaLCheckLoadedPresize AguaCheckerTable AguaCheckerInlinedData.
Import ListNotations X64Words X64 X64SetupStoreBytes X64TextImage
  X64CheckModeFrame X64CheckAPinBytes X64CheckAPinStart X64PinLoopFrame
  X64PinLoopRun X64PinLoopExit X64PinObservation X64DriverPinStart
  X64PinNumericBytes X64PinNumericStart X64PinNumericLoop
  X64PresizeBytes X64PresizeBodyBytes X64PresizeFrame X64PresizeState
  X64DriverPresize X64RomNamesBytes X64DriverRomBlock
  X64RomPairFrame X64CheckAOuter X64CheckASaved
  X64ExecutionBound X64NumericExecution X64StoreNumericSplit X64MatchedSegment
  X64ReaderAfterGuard X64ReaderAfterStores X64DriverCheckAComparison
  X64DriverNumericCheckA X64DriverNumericCapacity
  AguaLPhysicalLayout AguaLAbiLayout AguaLCheckerImage AguaLInitialReaderAbi
  AguaLNumericChecker AguaLCheckerABIResult AguaLCheckLoadedCapacity
  AguaLCheckLoadedPins AguaLCheckLoadedPresize.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverNumericPins.

Definition presizeCount := (capacityCount + 7 + loopSteps)%nat.

Local Opaque loopSteps capacityCount.
Lemma presize_count : Z.of_nat presizeCount = 375322.
Proof.
  assert (Before : Z.of_nat capacityCount = 11934).
  { rewrite capacity_count. vm_compute. reflexivity. }
  unfold presizeCount. rewrite !Nat2Z.inj_add, Before. exact (proj2 pin_step_count).
Qed.

Local Opaque checkerTable AguaCheckerInlinedData0001 checkerText fullPresizeBytes
  drive numericExecute pinRun Lockstep at_presize
  checkResult presizeContinuation internContinuation.

(** First derive the alternatives without the driver's prefix assumption.
    The error arm stops at ca_error, before any later ABI return. *)
Definition PinBranches b G input pins a out :=
  let m := loaded input pins in
  if Z.of_nat (List.length pins) <? 21375 then
    pc out = pinErrorPC b /\
    (forall k, checkResult input pins k = AguaL.Error (AguaL.Aborted (W 0)))
  else
    pc out = pinOffset b 61 /\
    ((exists extra, pins = AguaCheckerInlinedData0001 ++ extra /\
        PinPath b loopSteps (ReachedPresize b G m (machine out)) out /\
        InternResult input pins a) \/
     (exists j, (j < List.length AguaCheckerInlinedData0001)%nat /\
        Mismatch pins AguaCheckerInlinedData0001 j /\
        PinPath b (j*17+13) (PinFailed b G m j) out /\
        forall k, checkResult input pins k =
          if (j <? Datatypes.S (Datatypes.S k))%nat then AguaL.Error (AguaL.Aborted (W 0))
          else AguaL.Error AguaL.OutOfFuel)).

Theorem compared_pins b G input pins a t out :
  PinFits b -> LayoutOk G -> layoutTable G = checkerTable -> PinOffStack b G ->
  Z.of_nat (List.length pins) < wordModulus ->
  BeganPins b G input pins a t out -> PinBranches b G input pins a out.
Proof.
  intros Fits Layout Table Safe Size [[_ [_ [_ [Image Seen]]]] Frame].
  unfold PinObservation in Seen. unfold PinBranches. cbn zeta in Seen. cbn zeta.
  destruct (Z.of_nat (List.length pins) <? 21375) eqn:Short; [exact Seen|].
  destruct Seen as [At Paths]. split; [exact At|].
  destruct out as [d p]. cbn [pc] in At. subst p.
  destruct Paths as [[extra [Equal [_ Source]]]|[j [Index [Bad [_ Source]]]]].
  - left. exists extra. split; [exact Equal|]. split.
    + exact (paired_pin_match b G input pins extra d Fits Layout Table Safe Size Equal Frame Image).
    + intro k. rewrite Source, presize_continuation. reflexivity.
  - right. exists j. split; [exact Index|]. split; [exact Bad|]. split; [|exact Source].
    apply Z.ltb_ge in Short.
    refine (paired_pin_mismatch b G input pins j d Fits Layout Table Safe Size _
      Index Bad Frame Image).
    rewrite <- pin_length_nat. pose proof pin_rom_size. lia.
Qed.

Lemma continue_pins b d G base size sp input pins Q a t out p more :
  FromCapacity b d G base size sp input pins Q a t ->
  drive (pinTick b) 7 t more = Some (out,more) ->
  drive (pinTick b) loopSteps out more = Some (p,more) ->
  at_presize b d G base size sp input pins Q a p.
Proof.
  intros Reader Start Loop.
  pose proof (pin_post_bits b 7 _ t Reader more out more Start) as Later.
  exact (pin_post_bits b loopSteps _ out Later more p more Loop).
Qed.

Definition ReadyAtPresize b d G base size sp input pins a t p :=
  PresizeEntry b G input pins (machine t) p /\
  Slots b G (machine p) /\ TotalFits b /\ Apart b G /\
  TotalImage b (dmem (machine p)) /\
  (forall q, CodeOutside base size sp q -> dmem (machine p) q = dmem d q) /\
  InternResult input pins a.

Lemma presize_fields b d target base size ip pp sp input pins extra u v w a s t out p :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReadyAtEnter b d target G sp input pins u ->
  ReadyAtCheckA b G sp input pins u v w a ->
  ReadyAtPins b G input pins a s t ->
  BeganPins b G input pins a t out ->
  ReachedPresize b G (loaded input pins) (machine out) p ->
  InternResult input pins a ->
  ReadyAtPresize b d G base size sp input pins a t p.
Proof.
  intros (Call & Size & _ & _ & Fits & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & _ & _ & Future & Place & _) G [_ [Mode _]]
    [[_ [Before Entry]] [Dispatch [At [Layout _]]]] [Cap [Return _]]
    [Outcome _] Reached Source.
  pose proof (presize_entry_frame b G sp (machine u) input pins (machine w)
    a s t out p Layout eq_refl At Cap Return Outcome Reached) as Here.
  pose proof (presize_code_frame b d target base size ip pp sp input pins (machine u)
    (machine v) w a s t p Call Size Mode Before Entry Dispatch At Cap Return Here) as Keep.
  split; [exact Here|]. split.
  - exact (presize_slots b G sp (machine u) input pins (machine w) a s t out p
      Layout (abi_stack_size checkerTable base ip (List.length input) pp (List.length pins))
      At Cap Return Outcome Reached).
  - split; [unfold RomNamesFits in Fits; unfold TotalFits; lia|].
    split; [exact (total_apart b d target base size ip pp sp input pins Call Size Place)|].
    split; [|exact (conj Keep Source)].
    intros i x Cell. change (dmem (machine p) (presizeOffset b i) = Some x).
    rewrite (Keep _ (Place i (image_index i x Cell))). exact (Future i x Cell).
Qed.

Definition SplitAtPresize b d target bits steps terminal rest more t out p :=
  Point b target (State d (W (1675062+b))) bits steps terminal rest
    (capacityCount+7)%nat out more /\
  Point b target (State d (W (1675062+b))) bits steps terminal rest presizeCount p more /\
  SameSegment (pinTick b) 7 t more out /\
  SameSegment (pinTick b) loopSteps out more p.

Lemma pin_bounds_from_reader b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  PinFits b /\ Z.of_nat (List.length pins) < wordModulus /\
  pins = AguaCheckerInlinedData0001 ++ extra /\
  (Z.of_nat (List.length pins) <? 21375) = false.
Proof.
  intros (_ & _ & _ & Len & Fits & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & _ & Equal & _).
  split; [unfold RomNamesFits in Fits; unfold PinFits; lia|].
  split; [unfold halfModulus in Len; unfold wordModulus; lia|].
  split; [exact Equal|]. rewrite Equal, List.length_app.
  pose proof pin_rom_size. apply Z.ltb_ge. lia.
Qed.

Lemma reader_pins b d target base size ip pp sp input pins extra Q
    bits steps terminal rest mid u v w a s t more :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  pc terminal = target ->
  SplitAtCapacity b d target bits steps terminal rest mid a s t more ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReadyAtEnter b d target G sp input pins u ->
  ReadyAtCheckA b G sp input pins u v w a ->
  ReadyAtPins b G input pins a s t ->
  FromCapacity b d G base size sp input pins Q a t ->
  exists out p,
    SplitAtPresize b d target bits steps terminal rest more t out p /\
    BeganPins b G input pins a t out /\
    ReachedPresize b G (loaded input pins) (machine out) p /\
    ReadyAtPresize b d G base size sp input pins a t p /\
    at_presize b d G base size sp input pins Q a p.
Proof.
  intros Inputs PC [Previous _] G Ready Fields Pins Reader.
  destruct (pin_bounds_from_reader b d target base size ip pp sp input pins extra Inputs)
    as (Fits & Size & Equal & Long).
  pose proof Fields as [_ [_ [At [Layout _]]]].
  pose proof Pins as [Cap [Return [_ [_ [_ [Safe Code]]]]]].
  pose proof (matched_pin_guard b G sp (machine u) input pins (machine w)
    a s t Fits Layout eq_refl Size Safe At Cap Return Code) as Guard.
  unfold pinSteps in Guard. rewrite Long in Guard.
  destruct (advance_point _ _ _ _ _ _ _ _ _ _ _ _ _ PC Previous Guard)
    as (out & Inside & Numeric1 & Local1 & Began).
  pose proof (compared_pins b G input pins a t out Fits Layout eq_refl Safe Size Began) as Paths.
  unfold PinBranches in Paths. cbn zeta in Paths. rewrite Long in Paths.
  destruct Paths as [_ [[extra' [_ [Loop Source]]]|[j [Index [Bad _]]]]].
  - destruct (advance_point _ _ _ _ _ _ _ _ _ _ _ _ _ PC Inside Loop)
      as (p & Finish & Numeric2 & Local2 & Reached).
    exists out,p. split.
    + split; [exact Inside|]. split; [exact Finish|].
      exact (conj (conj Numeric1 Local1) (conj Numeric2 Local2)).
    + split; [exact Began|]. split; [exact Reached|]. split.
      * exact (presize_fields b d target base size ip pp sp input pins extra
          u v w a s t out p Inputs Ready Fields Pins Began Reached Source).
      * exact (continue_pins b d G base size sp input pins Q a t out p more Reader Local1 Local2).
  - exact (False_rect _ (prefix_agrees pins _ extra j Equal Index Bad)).
Qed.

Local Opaque ReadyAtEnter ReadyAtCheckA ReadyAtPins ReadyAtPresize
  SplitAtCheckA SplitAtCapacity SplitAtPresize FromCapacity.

Theorem mapped_pins b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  InitialSource input pins /\
  exists bound, forall abiBits, exists steps terminal rest mid u v w a s t more out p,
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
    at_presize b d G base size sp input pins
      (fun y => forall bits, Compared b G input pins terminal y bits) a p.
Proof.
  intros Inputs High Bytes Separate G.
  destruct (mapped_capacity b d target base size ip pp sp input pins extra
    Inputs High Bytes Separate) as [Source [bound ABI]].
  split; [exact Source|]. exists bound. intro abiBits.
  destruct (ABI abiBits) as
    (steps & terminal & rest & mid & u & v & w & a & s & t & more &
      Limit & Run & Return & Driver & Ready & TraceA & Fields & TraceCap & Pins & Later).
  destruct (reader_pins b d target base size ip pp sp input pins extra
    (fun y => forall bits, Compared b G input pins terminal y bits)
    abiBits steps terminal rest mid u v w a s t more Inputs (proj1 Driver)
    TraceCap Ready Fields Pins Later)
    as (out & p & Trace & Began & Reached & Here & Remaining).
  exists steps,terminal,rest,mid,u,v,w,a,s,t,more,out,p.
  split; [exact Limit|]. split; [exact Run|]. split; [exact Return|].
  split; [exact Driver|]. split; [exact Ready|]. split; [exact TraceA|].
  split; [exact Fields|]. split; [exact TraceCap|]. split; [exact Pins|].
  split; [exact Trace|]. split; [exact Began|]. split; [exact Reached|].
  exact (conj Here Remaining).
Qed.
End X64DriverNumericPins.
