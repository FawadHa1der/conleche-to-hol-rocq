(** Track both caller words through builtin_prelude and front_run.
    On a frontend rejection, the trace ends at the actual check_a RET
    with RAX = 1 and the interpreter returns the same heap and value.
    On success, enter and execute prepare_prelude on this stream. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64ExecutionBound X64NumericExecution
  X64MainMoves X64CheckerCallBytes X64InternCallBytes X64RomPairRun X64ReservedRows
  X64ReservedCall X64ReservedTrace X64DriverRomLs X64DriverReservedCalls X64RomPublishResult
  X64FrontCallBytes X64FrontCallFrame X64FrontCall X64FrontRun X64DriverFrontPair
  X64RomNamesHead X64FrontDecisionSteps X64FrontDecisionFrame X64FrontDecision X64PrepareRun
  AguaL AguaLReservedTail AguaLCheckLoadedPresize AguaLCheckLoadedNames AguaLCheckLoadedFront
  AguaCheckerInlinedPart004 AguaCheckerInlinedPart016 AguaCheckerInlinedPart041.
Import ListNotations X64Words X64 X64Memory X64ExecutionBound X64NumericExecution
  X64MainMoves X64CheckerCallBytes X64InternCallBytes X64RomPairRun X64ReservedRows
  X64ReservedCall X64ReservedTrace X64DriverRomLs X64DriverReservedCalls X64RomPublishResult
  X64FrontCallBytes X64FrontCallFrame X64FrontCall X64FrontRun X64DriverFrontPair
  X64RomNamesHead X64FrontDecisionSteps X64FrontDecisionFrame X64FrontDecision X64PrepareRun
  AguaLReservedTail AguaLCheckLoadedPresize AguaLCheckLoadedNames AguaLCheckLoadedFront.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverFrontDecision.
Local Opaque drive numericExecute secondDepth frontDepth fullCall AguaL.run
  internEntry written walkContinuation.

Definition Outer b u :=
  NameSlot (machine u) 7 (afterCall b) /\ NameSlot (machine u) 0 (W 0).

Lemma keep_outer b u v :
  Outer b u -> CallerLocals (machine u) (machine v) -> Outer b v.
Proof.
  intros [Ret Arg] Locals. split.
  - exact (cl_other _ _ Locals 7 _ ltac:(lia) ltac:(lia) Ret).
  - exact (cl_other _ _ Locals 0 _ ltac:(lia) ltac:(lia) Arg).
Qed.

Lemma prepare_outer b u v :
  Outer b u -> PreparedLocals (machine u) (machine v) -> Outer b v.
Proof.
  intros [Ret Arg] Locals. split.
  - exact (pl_other _ _ Locals 7 _ ltac:(lia) ltac:(lia) Ret).
  - exact (pl_other _ _ Locals 0 _ ltac:(lia) ltac:(lia) Arg).
Qed.

(** Ne is exactly the complement of the machine JE. *)
Lemma source_branch d :
  AguaL.evalCmp AguaL.Ne (regs d RAX) (W 0) = negb (frontPass d).
Proof. reflexivity. Qed.

Definition prepareNext input pins h a t u m initial : Branch :=
  fun prep r =>
    onResult (frontInline "intern_all_pins" r) (fun allPins final =>
      response frontDepth installTail
        (give (give (give (frontState input pins h a t initial)
          1 (regs (machine u) RAX) m) 2 prep r) 2 allPins final)).

Lemma rejected_source input pins h a t prefix u rest m :
  FrontDecision input pins h a t prefix u rest m -> frontPass (machine u) = false ->
  forall initial, walkContinuation input pins initial secondDepth = AguaL.Ok ([W 1],m).
Proof.
  intros Decision Fail initial. rewrite (Decision initial), source_branch, Fail. reflexivity.
Qed.

Lemma accepted_source input pins h a t prefix u rest m :
  FrontDecision input pins h a t prefix u rest m -> frontPass (machine u) = true ->
  SourceAt input pins "prepare_prelude" m (prepareNext input pins h a t u m).
Proof.
  intros Decision Pass initial. rewrite (Decision initial), source_branch, Pass.
  cbn [negb]. rewrite after_accept_calls. reflexivity.
Qed.

Definition Prepared b G input pins y bits h a t u m n s last :=
  exists steps final tail,
    drive numericExecute steps s last = Some (final,tail) /\
    drive numericExecute (n+steps) y bits = Some (final,tail) /\
    FrontExit b G "prepare_prelude" AguaCheckerInlinedFn1325 m s (afterPrepare b) final /\
    (FrontHalt b G input pins "prepare_prelude" m s final \/
     exists vs r,
       PrepareSuccess b G "prepare_prelude" m u s final vs r /\ Outer b final /\
       SourceReturned input pins (prepareNext input pins h a t u m) final r).

Lemma prepare_observation b G input pins y bits h a t u m n s last :
  Setup b G -> CallerAt b G (afterFront b) m u -> Outer b u ->
  PrepareEntry b G m (machine u) s ->
  SourceAt input pins "prepare_prelude" m (prepareNext input pins h a t u m) ->
  drive numericExecute n y bits = Some (s,last) ->
  Prepared b G input pins y bits h a t u m n s last.
Proof.
  intros SetupOk Ready Slots Entry Source Prior.
  destruct (run_prepare b G _ _ m u s SetupOk (prepare_binding b) Ready Entry) as [limit Run].
  destruct (Run last) as (steps & final & tail & _ & Trace & Exit).
  exists steps,final,tail. split; [exact Trace|].
  split; [exact (drive_more numericExecute n steps y bits s last final tail Prior Trace)|].
  split; [exact Exit|].
  destruct (prepare_cases b G _ _ m u s final SetupOk (prepare_binding b) Ready Entry Exit)
    as [[vs [r OK]]|Stop].
  - right. exists vs,r. split; [exact OK|].
    destruct OK as [_ [Value [_ [RAX [Locals _]]]]].
    split; [exact (prepare_outer b u final Slots Locals)|]. intro initial.
    rewrite (Source initial), Value, RAX. reflexivity.
  - left. exact (source_stop _ _ _ _ _ _ _ _ _ Source Stop).
Qed.

Definition DecisionObserved b G input pins y bits h a t prefix u rest m :=
  exists ticks s last,
    drive numericExecute ticks u rest = Some (s,last) /\
    drive numericExecute (prefix + ticks) y bits = Some (s,last) /\
    ((frontPass (machine u) = false /\ ticks = 7%nat /\
      Rejected b G m (machine u) s /\ pc s = afterCall b /\
      forall initial, walkContinuation input pins initial secondDepth = AguaL.Ok ([W 1],m)) \/
     (frontPass (machine u) = true /\
      SourceAt input pins "prepare_prelude" m (prepareNext input pins h a t u m) /\
      ((ticks = 5%nat /\ PrepareZero b G m (machine u) s) \/
       (ticks = 6%nat /\ PrepareEntry b G m (machine u) s /\
        Prepared b G input pins y bits h a t u m (prefix + ticks)%nat s last)))).

Theorem observe_decision b G input pins y bits h a t prefix u rest m :
  Setup b G -> CallerAt b G (afterFront b) m u -> Outer b u ->
  drive numericExecute prefix y bits = Some (u,rest) ->
  FrontDecision input pins h a t prefix u rest m ->
  DecisionObserved b G input pins y bits h a t prefix u rest m.
Proof.
  intros SetupOk Ready Slots Prior Decision.
  destruct (decide_front b G m u SetupOk Ready rest)
    as (ticks & s & last & Trace & Branches).
  pose proof (drive_more numericExecute prefix ticks y bits u rest s last Prior Trace) as Whole.
  exists ticks,s,last. split; [exact Trace|]. split; [exact Whole|].
  destruct Branches as [[Fail [Ticks Result]]|[Pass Choice]].
  - left. split; [exact Fail|]. split; [exact Ticks|]. split; [exact Result|].
    split; [exact (rejected_at _ _ _ _ _ _ Result (proj1 Slots))|].
    exact (rejected_source _ _ _ _ _ _ _ _ _ Decision Fail).
  - right. split; [exact Pass|].
    pose proof (accepted_source _ _ _ _ _ _ _ _ _ Decision Pass) as Source.
    split; [exact Source|].
    destruct Choice as [Zero|[Ticks Entry]].
    + left. exact Zero.
    + right. split; [exact Ticks|]. split; [exact Entry|].
      exact (prepare_observation b G input pins y bits h a t u m
        (prefix + ticks)%nat s last SetupOk Ready Slots Entry Source Whole).
Qed.

Definition FrontEndStop b G input pins y bits :=
  exists n final tail,
    drive numericExecute n y bits = Some (final,tail) /\
    ((exists m d, NullaryZero b G m d final) \/
     (exists f m s, FrontHalt b G input pins f m s final)).

Lemma follow_leg b G input pins y bits f fd dest ret continue prefix u rest m :
  Outer b u -> FrontLeg b G input pins y bits f fd dest ret continue prefix u rest m ->
  FrontEndStop b G input pins y bits \/
  exists n final tail r,
    drive numericExecute n y bits = Some (final,tail) /\
    CallerAt b G ret r final /\ Outer b final /\ continue n final tail r.
Proof.
  intros Slots (ticks & s & last & _ & Prior & [[_ Zero]|[_ [_ Run]]]).
  - left. exists (prefix + ticks)%nat,s,last. split; [exact Prior|].
    left. exists m,(machine u). exact Zero.
  - destruct Run as (limit & steps & final & tail & _ & _ & _ & Total & _ & Outcome).
    destruct Outcome as [Stop|(vs & r & OK & Next)].
    + left. exists (prefix+ticks+steps)%nat,final,tail. split; [exact Total|].
      right. exists f,m,s. exact Stop.
    + right. exists (prefix+ticks+steps)%nat,final,tail,r. split; [exact Total|].
      destruct OK as [_ [_ [_ [_ [Locals Ready]]]]].
      split; [exact Ready|]. split; [exact (keep_outer b u final Slots Locals)|exact Next].
Qed.

Definition Observed b G input pins y bits h :=
  FrontEndStop b G input pins y bits \/
  exists a t prefix u rest m,
    drive numericExecute prefix y bits = Some (u,rest) /\
    CallerAt b G (afterFront b) m u /\ Outer b u /\
    FrontDecision input pins h a t prefix u rest m /\
    DecisionObserved b G input pins y bits h a t prefix u rest m.

Theorem observe_pair b G input pins y bits prefix u rest h :
  Setup b G -> Outer b u -> FrontPair b G input pins y bits prefix u rest h ->
  Observed b G input pins y bits h.
Proof.
  intros SetupOk Slots Pair.
  destruct (follow_leg b G input pins y bits "builtin_prelude" AguaCheckerInlinedFn0128
    (builtinPC b) (afterBuiltin b) (AfterBuiltin b G input pins y bits h)
    prefix u rest h Slots Pair) as [Stop|(k & a & last & t & _ & _ & Kept & Front)].
  - left. exact Stop.
  - destruct (follow_leg b G input pins y bits "front_run" AguaCheckerInlinedFn0533
      (frontPC b) (afterFront b) (FrontDecision input pins h a t)
      k a last t Kept Front) as [Stop|(n & final & tail & m & Total & Ready & Saved & Decision)].
    + left. exact Stop.
    + right. exists a,t,n,final,tail,m.
      split; [exact Total|]. split; [exact Ready|]. split; [exact Saved|].
      split; [exact Decision|].
      exact (observe_decision b G input pins y bits h a t n final tail m
        SetupOk Ready Saved Total Decision).
Qed.

End X64DriverFrontDecision.
