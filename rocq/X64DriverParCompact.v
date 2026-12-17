(** Continue the actual fold return on its remaining bit stream.
    The zero-counter jump, internal plain error, abort and resource
    exhaustion are distinct from the Ret to afterCompact. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64MainMoves X64CheckerCallBytes X64RomPairRun X64RomNamesHead X64ReservedTrace
  X64FrontCallFrame X64FrontRun X64DriverFrontDecision X64InstallCountBytes
  X64InstallCount X64DriverAllPins X64CheckASibling X64CheckASiblingRun
  X64InstallFoldBytes X64InstallFoldCall X64InstallFoldRun X64DriverInstallFold
  X64ParCompactBytes X64ParCompactCall X64ParCompactRun
  AguaL AguaLCheckLoadedNames AguaLCheckLoadedFront AguaLInstallSource
  AguaLAbiLayout AguaCheckerTable.
Import ListNotations X64Words X64 X64ExecutionBound X64NumericExecution
  X64MainMoves X64CheckerCallBytes X64RomPairRun X64RomNamesHead X64ReservedTrace
  X64FrontCallFrame X64FrontRun X64DriverFrontDecision X64InstallCountBytes
  X64InstallCount X64DriverAllPins X64CheckASibling X64CheckASiblingRun
  X64InstallFoldBytes X64InstallFoldCall X64InstallFoldRun X64DriverInstallFold
  X64ParCompactBytes X64ParCompactCall X64ParCompactRun
  AguaLCheckLoadedNames AguaLCheckLoadedFront AguaLInstallSource AguaLAbiLayout.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverParCompact.
Local Opaque drive numericExecute secondDepth frontDepth AguaL.run checkerTable
  walkContinuation.

Record ReturnReady b G input pins u m : Prop := {
  rt_at : CallerAt b G (afterCompact b) m u;
  rt_outer : Outer b u;
  rt_source : CheckerReply input pins (compactValue (regs (machine u) RAX) m)
}.

Lemma after_compact_ready b G input pins u m s final vs t :
  CompactReady b G input pins u m ->
  CompactSuccess b G m u s final vs t ->
  ReturnReady b G input pins final t.
Proof.
  intros [_ [PC Arg] Source] [_ [Value [_ [ResultEq [Frame At]]]]].
  constructor.
  - exact At.
  - split.
    + exact (sl_word _ _ Frame 7 _ ltac:(lia)
        (spill_keeps (machine u) 7 _ ltac:(lia) ltac:(lia) PC)).
    + exact (sl_word _ _ Frame 0 _ ltac:(lia)
        (spill_keeps (machine u) 0 _ ltac:(lia) ltac:(lia) Arg)).
  - change (compactCall (regs (machine u) RAX) (W 0) m = AguaL.Ok (vs,t)) in Value.
    intros initial Zero. rewrite (Source initial Zero), Value, ResultEq. reflexivity.
Qed.

Definition CompactHalt b G input pins u m s final :=
  CompactStopped b G m u s final /\
  (pc final = exhaustedPC b \/
    exists e, e <> AguaL.OutOfFuel /\
      compactCall (regs (machine u) RAX) (W 0) m = AguaL.Error e /\
      CheckerReply input pins (AguaL.Error e)).

Lemma after_compact_halt b G input pins u m s final :
  CompactReady b G input pins u m ->
  CompactStopped b G m u s final ->
  CompactHalt b G input pins u m s final.
Proof.
  intros [_ _ Source] Stop. split; [exact Stop|].
  destruct Stop as [_ [[_ [e [Err [_ Plain]]]]|[[_ [Aborted _]]|Exhausted]]].
  - change (compactCall (regs (machine u) RAX) (W 0) m = AguaL.Error e) in Err.
    right. exists e. split; [exact (proj1 Plain)|]. split; [exact Err|].
    intros initial Zero. rewrite (Source initial Zero), Err. reflexivity.
  - change (compactCall (regs (machine u) RAX) (W 0) m =
      AguaL.Error (AguaL.Aborted (regs (machine final) RBX))) in Aborted.
    right. exists (AguaL.Aborted (regs (machine final) RBX)).
    split; [discriminate|]. split; [exact Aborted|].
    intros initial Zero. rewrite (Source initial Zero), Aborted. reflexivity.
  - left. exact Exhausted.
Qed.

Definition CompactTrace b G input pins y bits prefix u rest m :=
  exists ticks s last,
    drive numericExecute ticks u rest = Some (s,last) /\
    drive numericExecute (prefix+ticks) y bits = Some (s,last) /\
    ((ticks = 5%nat /\ CompactZero b G m (machine u) s) \/
     (ticks = 6%nat /\ CompactEntry b G m u s /\
       exists limit steps final remaining,
         (forall choices, exists n finish tail, (n <= limit)%nat /\
            drive numericExecute n s choices = Some (finish,tail) /\
            CompactExit b G m u s finish) /\
         (steps <= limit)%nat /\
         drive numericExecute steps s last = Some (final,remaining) /\
         drive numericExecute (ticks+steps) u rest = Some (final,remaining) /\
         drive numericExecute (prefix+ticks+steps) y bits = Some (final,remaining) /\
         CompactExit b G m u s final /\
         (CompactHalt b G input pins u m s final \/
          exists vs t, CompactSuccess b G m u s final vs t /\
            ReturnReady b G input pins final t))).

Theorem par_compact b G input pins y bits prefix u rest m :
  Setup b G -> drive numericExecute prefix y bits = Some (u,rest) ->
  CompactReady b G input pins u m ->
  CompactTrace b G input pins y bits prefix u rest m.
Proof.
  intros SetupOk Prior Ready.
  pose proof (cr_at _ _ _ _ _ _ Ready) as At.
  destruct (compact_transfer b G m u SetupOk At (proj2 (cr_outer _ _ _ _ _ _ Ready)) rest)
    as (ticks & s & last & Trace & Branch).
  pose proof (drive_more numericExecute prefix ticks y bits u rest s last Prior Trace) as Whole.
  exists ticks,s,last. split; [exact Trace|]. split; [exact Whole|].
  destruct Branch as [Zero|[Ticks Entry]].
  - left. exact Zero.
  - right. split; [exact Ticks|]. split; [exact Entry|].
    destruct (run_compact b G m u s SetupOk Entry) as [limit All].
    destruct (All last) as (steps & final & remaining & Short & Run & Exit).
    exists limit,steps,final,remaining. split; [exact All|]. split; [exact Short|].
    split; [exact Run|].
    split; [exact (drive_more numericExecute ticks steps u rest s last final remaining Trace Run)|].
    split; [exact (drive_more numericExecute (prefix+ticks) steps y bits s last final remaining Whole Run)|].
    split; [exact Exit|].
    destruct (compact_cases b G m u s final SetupOk Entry Exit) as [(vs & t & Success)|Stop].
    + right. exists vs,t. split; [exact Success|].
      exact (after_compact_ready _ _ _ _ _ _ _ _ _ _ Ready Success).
    + left. exact (after_compact_halt _ _ _ _ _ _ _ _ Ready Stop).
Qed.

Definition AfterFold b G input pins y bits u m :=
  exists n v rest, drive numericExecute n y bits = Some (v,rest) /\
    (FoldZero b G m (machine u) v \/
     exists s, FoldEntry b G m (machine u) s /\ FoldExit b G m u s v /\
       (FoldHalt b G input pins u m s v \/
        exists vs t, FoldSuccess b G m u s v vs t /\ CompactReady b G input pins v t /\
          CompactTrace b G input pins y bits n v rest t)).

Lemma after_fold_trace b G input pins y bits prefix u rest m :
  Setup b G -> FoldTrace b G input pins y bits prefix u rest m ->
  AfterFold b G input pins y bits u m.
Proof.
  intros SetupOk (ticks & s & last & _ & Whole & Branch).
  destruct Branch as [[_ Stop]|[_ [Entry More]]].
  - exists (prefix+ticks)%nat,s,last. split; [exact Whole|]. left. exact Stop.
  - destruct More as (bound & steps & final & remaining & _ & _ & _ & _ & Total & Exit & Cases).
    exists (prefix+ticks+steps)%nat,final,remaining. split; [exact Total|].
    right. exists s. split; [exact Entry|]. split; [exact Exit|].
    destruct Cases as [Halt|(vs & t & OK & Ready)].
    + left. exact Halt.
    + right. exists vs,t. split; [exact OK|]. split; [exact Ready|].
      exact (par_compact _ _ _ _ _ _ _ _ _ _ SetupOk Total Ready).
Qed.

Theorem abi_compact b base ip ni pp np input pins y bits :
  let G := abiLayout checkerTable base ip ni pp np in
  Setup b G -> PinsObserved b G input pins y bits ->
  FrontEndStop b G input pins y bits \/
  exists n u rest m s last,
    drive numericExecute n y bits = Some (u,rest) /\
    drive numericExecute 6 u rest = Some (s,last) /\
    drive numericExecute (n+6) y bits = Some (s,last) /\
    CountFound b G m (machine u) s /\ InstallReady b G input pins s m /\
    FoldTrace b G input pins y bits (n+6)%nat s last m /\
    AfterFold b G input pins y bits s m.
Proof.
  intros G SetupOk Prior.
  destruct (abi_fold b base ip ni pp np input pins y bits SetupOk Prior)
    as [Stop|(n & u & rest & m & s & last & Head & Step & Total & Read & Ready & Run)].
  - left. exact Stop.
  - right. exists n,u,rest,m,s,last. split; [exact Head|]. split; [exact Step|].
    split; [exact Total|]. split; [exact Read|]. split; [exact Ready|]. split; [exact Run|].
    exact (after_fold_trace _ _ _ _ _ _ _ _ _ _ SetupOk Run).
Qed.
End X64DriverParCompact.
