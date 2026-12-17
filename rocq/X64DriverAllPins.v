(** Continue the same numeric execution on the remaining choices.
    The all-pins call reuses the checked nullary rows and the real
    checker binding. A normal return now executes the source Assign
    and the corresponding machine count load before install_fold_go. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64MainMoves X64CheckerCallBytes X64CheckAPinBytes X64RomPairRun X64RomNamesHead
  X64ReservedTrace X64DriverRomLs X64FrontCallBytes X64FrontCallFrame X64FrontCall
  X64FrontRun X64DriverFrontPair X64PrepareRun X64DriverFrontDecision
  X64InstallCountBytes X64InstallCountRead X64InstallCountSteps X64InstallCount
  AguaL AguaLCheckLoadedPresize AguaLCheckLoadedNames AguaLCheckLoadedFront
  AguaLInstallSource AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout
  AguaCheckerTable AguaCheckerInlinedPart025.
Import ListNotations X64Words X64 X64ExecutionBound X64NumericExecution
  X64MainMoves X64CheckerCallBytes X64CheckAPinBytes X64RomPairRun X64RomNamesHead
  X64ReservedTrace X64DriverRomLs X64FrontCallBytes X64FrontCallFrame X64FrontCall
  X64FrontRun X64DriverFrontPair X64PrepareRun X64DriverFrontDecision
  X64InstallCountBytes X64InstallCountRead X64InstallCountSteps X64InstallCount
  AguaLCheckLoadedPresize AguaLCheckLoadedNames AguaLCheckLoadedFront
  AguaLInstallSource AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverAllPins.
Local Opaque drive numericExecute secondDepth frontDepth AguaL.run AguaL.ld64
  checkerTable internEntry walkContinuation.

Record InstallReady b G input pins u m : Prop := {
  ir_at : CallerAt b G (installArgsPC b) m u;
  ir_outer : Outer b u;
  ir_local : NameSlot (machine u) 3 (regs (machine u) RAX);
  ir_load : AguaL.ld64 m (AguaL.tier0 67) (W 0) = AguaL.Ok (regs (machine u) RAX);
  ir_source : sourceAt input pins (regs (machine u) RAX) m
}.

Definition pinsState input pins h a t u m v r initial :=
  give (give (frontState input pins h a t initial) 1 (regs (machine u) RAX) m)
    2 (regs (machine v) RAX) r.
Definition afterPinsValue input pins h a t u m v r initial : Branch :=
  fun x final => response frontDepth installTail
    (give (pinsState input pins h a t u m v r initial) 2 x final).

Definition CountSource input pins m :=
  forall initial, walkContinuation input pins initial secondDepth =
    match countLoad m with
    | AguaL.Error e => AguaL.Error e
    | AguaL.Ok count =>
        onResult (foldCall count m) (foldValue (regs (machine initial) RDI))
    end.

Lemma pins_argument input pins h a t u m v r initial x final :
  AguaL.locals (give (pinsState input pins h a t u m v r initial) 2 x final) 0 =
    regs (machine initial) RDI.
Proof.
  assert (Keep : forall s : AguaL.state,
      AguaL.locals (give (give (give (give (give s 2 (W 0) h)
        2 (regs (machine a) RAX) t) 1 (regs (machine u) RAX) m)
        2 (regs (machine v) RAX) r) 2 x final) 0 = AguaL.locals s 0).
  { intro s. reflexivity. }
  unfold pinsState, frontState, preludeState.
  rewrite Keep. exact (intern_argument input pins initial).
Qed.

Lemma pins_source input pins h a t u m v r final w :
  SourceReturned input pins (afterPinsValue input pins h a t u m v r) final w ->
  CountSource input pins w.
Proof.
  intros Source initial. rewrite (Source initial).
  unfold afterPinsValue. rewrite install_response, pins_argument. reflexivity.
Qed.

Lemma count_ready b G input pins u m s :
  Outer b u -> CountSource input pins m ->
  CountFound b G m (machine u) s -> InstallReady b G input pins s m.
Proof.
  intros [Ret Arg] Source [At Pos Read _ _ _ _ Slot Kept]. constructor.
  - exact At.
  - split.
    + exact (Kept 7%nat _ ltac:(lia) ltac:(lia) ltac:(lia) Ret).
    + exact (Kept 0%nat _ ltac:(lia) ltac:(lia) ltac:(lia) Arg).
  - exact Slot.
  - exact Read.
  - intros initial Zero. rewrite (Source initial), Read, Zero. reflexivity.
Qed.

Definition CountTrace b G input pins y bits prefix u rest m :=
  exists ticks s last,
    drive numericExecute ticks u rest = Some (s,last) /\
    drive numericExecute (prefix+ticks) y bits = Some (s,last) /\
    ((ticks = 3%nat /\ CountError b G m (machine u) s /\
      forall initial, walkContinuation input pins initial secondDepth =
        AguaL.Error AguaL.OutOfBounds) \/
     (ticks = 6%nat /\ CountFound b G m (machine u) s /\
      InstallReady b G input pins s m)).

Lemma after_all_pins b G input pins y bits prefix u rest m :
  Setup b G -> drive numericExecute prefix y bits = Some (u,rest) ->
  CallerAt b G (afterAllPins b) m u -> Outer b u -> CountSource input pins m ->
  CountTrace b G input pins y bits prefix u rest m.
Proof.
  intros SetupOk Prior Ready Slots Source.
  destruct (load_count b G m u SetupOk Ready rest)
    as (ticks & s & last & Trace & Outcome).
  exists ticks,s,last. split; [exact Trace|].
  split; [exact (drive_more numericExecute prefix ticks y bits u rest s last Prior Trace)|].
  destruct Outcome as [[Ticks Error]|[Ticks Found]].
  - left. split; [exact Ticks|]. split; [exact Error|].
    intro initial. rewrite (Source initial), (ce_source _ _ _ _ _ Error). reflexivity.
  - right. split; [exact Ticks|]. split; [exact Found|].
    exact (count_ready _ _ _ _ _ _ _ Slots Source Found).
Qed.

Definition PinsObserved b G input pins y bits :=
  FrontEndStop b G input pins y bits \/
  exists n u rest m,
    drive numericExecute n y bits = Some (u,rest) /\
    CallerAt b G (afterAllPins b) m u /\ Outer b u /\
    CountSource input pins m /\ CountTrace b G input pins y bits n u rest m.

Lemma execute_all_pins b G input pins y bits h a t u m prefix v rest r :
  Setup b G -> drive numericExecute prefix y bits = Some (v,rest) ->
  CallerAt b G (afterPrepare b) r v -> Outer b v ->
  SourceReturned input pins (prepareNext input pins h a t u m) v r ->
  PinsObserved b G input pins y bits.
Proof.
  intros SetupOk Prior Ready Slots Source.
  pose (next := afterPinsValue input pins h a t u m v r).
  pose (resumeAt := (fun (_ : nat) (_ : state) (_ : Bits) (w : AguaL.mem) => CountSource input pins w)).
  assert (View : SourceAt input pins "intern_all_pins" r next).
  { intro initial. exact (Source initial). }
  assert (Leg : FrontLeg b G input pins y bits "intern_all_pins" AguaCheckerInlinedFn0810
    (allPinsPC b) (afterAllPins b) resumeAt prefix v rest r).
  { refine (execute_leg b G input pins y bits (afterPrepare b) allPinsOctets
      "intern_all_pins" AguaCheckerInlinedFn0810 (allPinsPC b) (afterAllPins b)
      next resumeAt prefix v rest r SetupOk (allPins_slice b) (allPins_rows b)
      eq_refl (all_pins_binding b) Prior Ready View _).
    intros count final tail w _ _ Answer.
    exact (pins_source input pins h a t u m v r final w Answer). }
  destruct (follow_leg b G input pins y bits "intern_all_pins" AguaCheckerInlinedFn0810
    (allPinsPC b) (afterAllPins b) resumeAt prefix v rest r Slots Leg)
    as [Stopped|(n & final & tail & w & Total & At & OuterWords & Read)].
  - left. exact Stopped.
  - right. exists n,final,tail,w.
    split; [exact Total|]. split; [exact At|]. split; [exact OuterWords|].
    split; [exact Read|].
    exact (after_all_pins b G input pins y bits n final tail w SetupOk Total At OuterWords Read).
Qed.

Theorem after_prepare b G input pins y bits h a t u m n s last :
  Setup b G -> Prepared b G input pins y bits h a t u m n s last ->
  PinsObserved b G input pins y bits.
Proof.
  intros SetupOk (steps & final & tail & _ & Total & _ & Outcome).
  destruct Outcome as [Stop|(vs & r & Success & Slots & Answer)].
  - left. exists (n+steps)%nat,final,tail. split; [exact Total|].
    right. exists "prepare_prelude",m,s. exact Stop.
  - destruct Success as [_ [_ [_ [_ [_ Ready]]]]].
    exact (execute_all_pins b G input pins y bits h a t u m (n+steps)%nat final tail r
      SetupOk Total Ready Slots Answer).
Qed.

(** In the physical ABI, the descriptor length is invariant at 2^32.
    Eliminate the out-of-bounds alternative without assuming anything
    about the value of the count, or success of either later call. *)
Theorem abi_install b base ip ni pp np input pins y bits :
  let G := abiLayout checkerTable base ip ni pp np in
  Setup b G -> PinsObserved b G input pins y bits ->
  FrontEndStop b G input pins y bits \/
  exists n u rest m s last,
    drive numericExecute n y bits = Some (u,rest) /\
    drive numericExecute 6 u rest = Some (s,last) /\
    drive numericExecute (n+6) y bits = Some (s,last) /\
    CountFound b G m (machine u) s /\ InstallReady b G input pins s m.
Proof.
  intros G SetupOk [Stopped|(n & u & rest & m & Prior & Ready & _ & _ & Trace)].
  - left. exact Stopped.
  - destruct Trace as (ticks & s & last & Steps & Whole & [[_ [Error _]]|[Ticks Finish]]).
    + pose proof (fc_memory _ _ _ _ _ Ready) as Mem.
      pose proof (checked_count_size G m (machine u) (su_layout _ _ SetupOk)
        (su_table _ _ SetupOk) Mem) as Size.
      rewrite (abi_count_size base ip ni pp np m (machine u) Mem) in Size.
      rewrite (ce_empty _ _ _ _ _ Error) in Size. discriminate.
    + subst ticks. right. exists n,u,rest,m,s,last.
      exact (conj Prior (conj Steps (conj Whole Finish))).
Qed.

End X64DriverAllPins.
