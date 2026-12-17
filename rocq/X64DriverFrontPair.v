(** Resume on the same stream at the actual RET to check_a. Both
    frontend calls are mandatory on their respective normal paths.
    Source errors propagate to the check_a continuation, while a
    physical exhaustion has no interpreter-result obligation. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64ExecutionBound X64NumericExecution
  X64MainMoves X64CheckerCallBytes X64InternCallBytes X64RomPairRun X64ReservedRows
  X64ReservedCall X64ReservedTrace X64DriverRomLs X64DriverReservedCalls X64RomPublishResult
  X64FrontCallBytes X64FrontCallFrame X64FrontCall X64FrontRun
  AguaL AguaLReservedTail AguaLCheckLoadedPresize AguaLCheckLoadedNames AguaLCheckLoadedFront
  AguaCheckerInlinedPart004 AguaCheckerInlinedPart016.
Import ListNotations X64Words X64 X64Memory X64ExecutionBound X64NumericExecution
  X64MainMoves X64CheckerCallBytes X64InternCallBytes X64RomPairRun X64ReservedRows
  X64ReservedCall X64ReservedTrace X64DriverRomLs X64DriverReservedCalls X64RomPublishResult
  X64FrontCallBytes X64FrontCallFrame X64FrontCall X64FrontRun
  AguaLReservedTail AguaLCheckLoadedPresize AguaLCheckLoadedNames AguaLCheckLoadedFront.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverFrontPair.
Local Opaque drive numericExecute secondDepth frontDepth fullCall AguaL.run
  internEntry written walkContinuation.

Definition SourceAt input pins f h (next : state -> Branch) :=
  forall initial, walkContinuation input pins initial secondDepth =
    onResult (frontInline f h) (next initial).
Definition SourceReturned input pins (next : state -> Branch) u m :=
  forall initial, walkContinuation input pins initial secondDepth =
    next initial (regs (machine u) RAX) m.

Definition FrontHalt b G input pins f h s final :=
  FrontStopped b G f h s final /\
  (pc final = exhaustedPC b \/
   exists e, frontInline f h = AguaL.Error e /\
     forall initial, walkContinuation input pins initial secondDepth = AguaL.Error e).

Lemma source_stop b G input pins f h s final next :
  SourceAt input pins f h next -> FrontStopped b G f h s final ->
  FrontHalt b G input pins f h s final.
Proof.
  intros View Stop. split; [exact Stop|].
  destruct Stop as [_ [[_ [e [Err _]]]|[[_ [Aborted _]]|Exhausted]]].
  - right. exists e. split; [exact Err|]. intro initial. rewrite (View initial), Err. reflexivity.
  - right. exists (AguaL.Aborted (regs (machine final) RBX)).
    split; [exact Aborted|]. intro initial. rewrite (View initial), Aborted. reflexivity.
  - left. exact Exhausted.
Qed.

Definition FrontLeg b G input pins y bits f fd dest ret (continue : ResumeAt)
    prefix u rest h :=
  exists ticks s last,
    drive numericExecute ticks u rest = Some (s,last) /\
    drive numericExecute (prefix + ticks) y bits = Some (s,last) /\
    ((ticks = 3%nat /\ NullaryZero b G h (machine u) s) \/
     (ticks = 4%nat /\ NullaryEntry b G h dest ret (machine u) s /\
       exists limit steps final remaining,
         (forall choices, exists n finish tail, (n <= limit)%nat /\
           drive numericExecute n s choices = Some (finish,tail) /\
           FrontExit b G f fd h s ret finish) /\
         (steps <= limit)%nat /\
         drive numericExecute steps s last = Some (final,remaining) /\
         drive numericExecute (prefix + ticks + steps) y bits = Some (final,remaining) /\
         FrontExit b G f fd h s ret final /\
         (FrontHalt b G input pins f h s final \/
          exists vs m, FrontSuccess b G f h u s ret final vs m /\
            continue (prefix + ticks + steps)%nat final remaining m))).

Theorem execute_leg b G input pins y bits p xs f fd dest ret next (continue : ResumeAt) prefix u rest h :
  Setup b G -> LinkedSlice b p xs -> NullaryRows b p xs dest ->
  ret = offset p 20 -> NullaryBinding b f fd dest ->
  drive numericExecute prefix y bits = Some (u,rest) -> CallerAt b G p h u ->
  SourceAt input pins f h next ->
  (forall n final tail m, drive numericExecute n y bits = Some (final,tail) ->
    CallerAt b G ret m final -> SourceReturned input pins next final m ->
    continue n final tail m) ->
  FrontLeg b G input pins y bits f fd dest ret continue prefix u rest h.
Proof.
  intros SetupOk Slice Rows Ret Binding Prior Ready View Continue.
  subst ret.
  destruct (nullary_transfer _ _ _ _ _ _ _ Slice Rows SetupOk Ready rest)
    as (ticks & s & last & Trace & Branches).
  pose proof (drive_more numericExecute prefix ticks y bits u rest s last Prior Trace) as Whole.
  exists ticks,s,last. split; [exact Trace|]. split; [exact Whole|].
  destruct Branches as [Zero|[Ticks Entry]].
  - left. exact Zero.
  - right. split; [exact Ticks|]. split; [exact Entry|].
    destruct (run_nullary _ _ _ _ _ _ _ _ _ _ SetupOk Binding Ready Entry) as [limit Run].
    destruct (Run last) as (steps & final & remaining & Short & Drive & Exit).
    pose proof (drive_more numericExecute (prefix + ticks)%nat steps y bits s last
      final remaining Whole Drive) as Total.
    exists limit,steps,final,remaining. split; [exact Run|]. split; [exact Short|].
    split; [exact Drive|]. split; [exact Total|]. split; [exact Exit|].
    destruct (front_cases _ _ _ _ _ _ _ _ _ _ _ SetupOk Binding Ready Entry Exit)
      as [[vs [m OK]]|Stop].
    + right. exists vs,m. split; [exact OK|].
      destruct OK as [_ [Value [_ [RAX [_ At]]]]].
      apply (Continue _ final remaining m Total At). intro initial.
      rewrite (View initial), Value, RAX. reflexivity.
    + left. exact (source_stop _ _ _ _ _ _ _ _ _ View Stop).
Qed.

Definition preludeState input pins h initial :=
  give (internEntry input pins initial) 2 (W 0) h.
Definition frontState input pins h a t initial :=
  give (preludeState input pins h initial) 2 (regs (machine a) RAX) t.

Definition FrontDecision input pins h a t : ResumeAt :=
  fun _ final _ m =>
  forall initial, walkContinuation input pins initial secondDepth =
    if AguaL.evalCmp AguaL.Ne (regs (machine final) RAX) (W 0)
    then AguaL.Ok ([W 1],m)
    else response frontDepth afterAccept
      (give (frontState input pins h a t initial) 1 (regs (machine final) RAX) m).

Definition AfterBuiltin b G input pins y bits h : ResumeAt :=
  fun prefix a rest t =>
  FrontLeg b G input pins y bits "front_run" AguaCheckerInlinedFn0533
    (frontPC b) (afterFront b) (FrontDecision input pins h a t) prefix a rest t.

Definition FrontPair b G input pins y bits prefix u rest h :=
  FrontLeg b G input pins y bits "builtin_prelude" AguaCheckerInlinedFn0128
    (builtinPC b) (afterBuiltin b) (AfterBuiltin b G input pins y bits h) prefix u rest h.

Theorem after_published b G input pins y bits prefix u rest h :
  Setup b G -> drive numericExecute prefix y bits = Some (u,rest) ->
  CallerAt b G (afterInternCall b) h u ->
  fullCall input pins = AguaL.Ok ([W 0],h) ->
  FrontPair b G input pins y bits prefix u rest h.
Proof.
  intros SetupOk Prior Ready Value.
  refine (execute_leg b G input pins y bits (afterInternCall b) builtinOctets
    "builtin_prelude" AguaCheckerInlinedFn0128 (builtinPC b) (afterBuiltin b)
    (fun initial => afterBuiltinValue frontDepth (preludeState input pins h initial))
    (AfterBuiltin b G input pins y bits h) prefix u rest h SetupOk
    (builtin_slice b) (builtin_rows b) eq_refl (builtin_binding b) Prior Ready _ _).
  - intro initial. exact (published_frontend _ _ initial h Value).
  - intros k a tail t First At Answer.
    refine (execute_leg b G input pins y bits (afterBuiltin b) frontOctets
      "front_run" AguaCheckerInlinedFn0533 (frontPC b) (afterFront b)
      (fun initial => afterFrontValue frontDepth (frontState input pins h a t initial))
      (FrontDecision input pins h a t) k a tail t SetupOk
      (front_slice b) (front_rows b) eq_refl (front_binding b) First At _ _).
    + intro initial. exact (Answer initial).
    + intros n final last m _ _ Result. intro initial. exact (Result initial).
Qed.

(** Consume the exact final branch of the three guarded sibling calls.
    Its successful publication now carries the inherited fuel bound. *)
Theorem continue_returned b G input pins y bits ls zero n u rest m :
  Setup b G ->
  Returned b G input pins y bits (afterInternCall b) ls zero n u rest m ->
  exists ticks final last,
    drive numericExecute ticks u rest = Some (final,last) /\
    drive numericExecute (n + ticks) y bits = Some (final,last) /\
    ((ticks = 4%nat /\ GuardRejected b G m 4 (machine u) final /\
        fullCall input pins = AguaL.Error (AguaL.Aborted (W 0))) \/
     (ticks = 19%nat /\ Published b G m (machine u) ls zero (afterInternCall b) final /\
        U (regs (machine final) R14) <= 4611686018427366514 /\
        fullCall input pins = AguaL.Ok ([W 0], written m ls zero (regs (machine u) RAX)) /\
        FrontPair b G input pins y bits (n + ticks)%nat final last
          (written m ls zero (regs (machine u) RAX)))).
Proof.
  intros SetupOk (ticks & final & last & Trace & Prior & Branches).
  exists ticks,final,last. split; [exact Trace|]. split; [exact Prior|].
  destruct Branches as [Rejected|[Ticks [Pub [Bound Value]]]].
  - left. exact Rejected.
  - right. split; [exact Ticks|]. split; [exact Pub|]. split; [exact Bound|].
    split; [exact Value|].
    exact (after_published _ _ _ _ _ _ _ _ _ _ SetupOk Prior
      (published_caller _ _ _ _ _ _ _ Pub Bound) Value).
Qed.
End X64DriverFrontPair.
