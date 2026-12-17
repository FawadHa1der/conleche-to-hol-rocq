(** From a measured count to the next check_a sibling. The history
    carries both the local drives and the same prefix's choices.
    Exhaustion is a machine exit, with no implied interpreter error. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64MainMoves X64CheckerCallBytes X64RomPairRun X64RomNamesHead X64ReservedTrace
  X64FrontCallFrame X64FrontRun X64DriverFrontDecision X64InstallCountBytes
  X64InstallCount X64DriverAllPins X64CheckASibling X64CheckASiblingRun
  X64InstallFoldBytes X64InstallFoldCall X64InstallFoldRun
  AguaL AguaLCheckLoadedNames AguaLCheckLoadedFront AguaLInstallSource
  AguaLAbiLayout AguaCheckerTable.
Import ListNotations X64Words X64 X64ExecutionBound X64NumericExecution
  X64MainMoves X64CheckerCallBytes X64RomPairRun X64RomNamesHead X64ReservedTrace
  X64FrontCallFrame X64FrontRun X64DriverFrontDecision X64InstallCountBytes
  X64InstallCount X64DriverAllPins X64CheckASibling X64CheckASiblingRun
  X64InstallFoldBytes X64InstallFoldCall X64InstallFoldRun
  AguaLCheckLoadedNames AguaLCheckLoadedFront AguaLInstallSource AguaLAbiLayout.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverInstallFold.
Local Opaque drive numericExecute secondDepth frontDepth AguaL.run checkerTable
  walkContinuation.

Definition CheckerReply input pins (r : Reply) :=
  forall initial, regs (machine initial) RDI = W 0 ->
    walkContinuation input pins initial secondDepth = r.

Record CompactReady b G input pins u m : Prop := {
  cr_at : CallerAt b G (afterFold b) m u;
  cr_outer : Outer b u;
  cr_source : CheckerReply input pins
    (onResult (compactCall (regs (machine u) RAX) (W 0) m) compactValue)
}.

Lemma after_fold_ready b G input pins u m s final vs t :
  InstallReady b G input pins u m ->
  FoldSuccess b G m u s final vs t ->
  CompactReady b G input pins final t.
Proof.
  intros [_ [PC Arg] _ _ Source] [_ [Value [_ [ResultEq [Frame At]]]]].
  constructor.
  - exact At.
  - split.
    + exact (sl_word _ _ Frame 7 _ ltac:(lia) PC).
    + exact (sl_word _ _ Frame 0 _ ltac:(lia) Arg).
  - change (foldCall (regs (machine u) RAX) m = AguaL.Ok (vs,t)) in Value.
    intros initial Zero. rewrite (Source initial Zero), Value, ResultEq. reflexivity.
Qed.

Definition FoldHalt b G input pins u m s final :=
  FoldStopped b G m u s final /\
  (pc final = exhaustedPC b \/
    exists e, e <> AguaL.OutOfFuel /\
      foldCall (regs (machine u) RAX) m = AguaL.Error e /\
      CheckerReply input pins (AguaL.Error e)).

Lemma after_fold_halt b G input pins u m s final :
  InstallReady b G input pins u m ->
  FoldStopped b G m u s final ->
  FoldHalt b G input pins u m s final.
Proof.
  intros [_ _ _ _ Source] Stop. split; [exact Stop|].
  destruct Stop as [_ [[_ [e [Err [_ Plain]]]]|[[_ [Aborted _]]|Exhausted]]].
  - change (foldCall (regs (machine u) RAX) m = AguaL.Error e) in Err.
    right. exists e. split; [exact (proj1 Plain)|]. split; [exact Err|].
    intros initial Zero. rewrite (Source initial Zero), Err. reflexivity.
  - change (foldCall (regs (machine u) RAX) m =
      AguaL.Error (AguaL.Aborted (regs (machine final) RBX))) in Aborted.
    right. exists (AguaL.Aborted (regs (machine final) RBX)).
    split; [discriminate|]. split; [exact Aborted|].
    intros initial Zero. rewrite (Source initial Zero), Aborted. reflexivity.
  - left. exact Exhausted.
Qed.

Definition FoldTrace b G input pins y bits prefix u rest m :=
  exists ticks s last,
    drive numericExecute ticks u rest = Some (s,last) /\
    drive numericExecute (prefix+ticks) y bits = Some (s,last) /\
    ((ticks = 5%nat /\ FoldZero b G m (machine u) s) \/
     (ticks = 6%nat /\ FoldEntry b G m (machine u) s /\
       exists limit steps final remaining,
         (forall choices, exists n finish tail, (n <= limit)%nat /\
            drive numericExecute n s choices = Some (finish,tail) /\
            FoldExit b G m u s finish) /\
         (steps <= limit)%nat /\
         drive numericExecute steps s last = Some (final,remaining) /\
         drive numericExecute (ticks+steps) u rest = Some (final,remaining) /\
         drive numericExecute (prefix+ticks+steps) y bits = Some (final,remaining) /\
         FoldExit b G m u s final /\
         (FoldHalt b G input pins u m s final \/
          exists vs t, FoldSuccess b G m u s final vs t /\
            CompactReady b G input pins final t))).

Theorem install_fold b G input pins y bits prefix u rest m :
  Setup b G -> drive numericExecute prefix y bits = Some (u,rest) ->
  InstallReady b G input pins u m ->
  FoldTrace b G input pins y bits prefix u rest m.
Proof.
  intros SetupOk Prior Ready.
  pose proof (ir_at _ _ _ _ _ _ Ready) as At.
  destruct (fold_transfer b G m u SetupOk At (ir_local _ _ _ _ _ _ Ready) rest)
    as (ticks & s & last & Trace & Branch).
  pose proof (drive_more numericExecute prefix ticks y bits u rest s last Prior Trace) as Whole.
  exists ticks,s,last. split; [exact Trace|]. split; [exact Whole|].
  destruct Branch as [Zero|[Ticks Entry]].
  - left. exact Zero.
  - right. split; [exact Ticks|]. split; [exact Entry|].
    destruct (run_fold b G m u s SetupOk At Entry) as [limit All].
    destruct (All last) as (steps & final & remaining & Short & Run & Exit).
    exists limit,steps,final,remaining. split; [exact All|]. split; [exact Short|].
    split; [exact Run|].
    split; [exact (drive_more numericExecute ticks steps u rest s last final remaining Trace Run)|].
    split; [exact (drive_more numericExecute (prefix+ticks) steps y bits s last final remaining Whole Run)|].
    split; [exact Exit|].
    destruct (fold_cases b G m u s final SetupOk At Entry Exit) as [(vs & t & Success)|Stop].
    + right. exists vs,t. split; [exact Success|].
      exact (after_fold_ready _ _ _ _ _ _ _ _ _ _ Ready Success).
    + left. exact (after_fold_halt _ _ _ _ _ _ _ _ Ready Stop).
Qed.

Theorem abi_fold b base ip ni pp np input pins y bits :
  let G := abiLayout checkerTable base ip ni pp np in
  Setup b G -> PinsObserved b G input pins y bits ->
  FrontEndStop b G input pins y bits \/
  exists n u rest m s last,
    drive numericExecute n y bits = Some (u,rest) /\
    drive numericExecute 6 u rest = Some (s,last) /\
    drive numericExecute (n+6) y bits = Some (s,last) /\
    CountFound b G m (machine u) s /\ InstallReady b G input pins s m /\
    FoldTrace b G input pins y bits (n+6)%nat s last m.
Proof.
  intros G SetupOk Prior.
  destruct (abi_install b base ip ni pp np input pins y bits SetupOk Prior)
    as [Stop|(n & u & rest & m & s & last & Head & Step & Total & Read & Ready)].
  - left. exact Stop.
  - right. exists n,u,rest,m,s,last. split; [exact Head|]. split; [exact Step|].
    split; [exact Total|]. split; [exact Read|]. split; [exact Ready|].
    exact (install_fold b G input pins y bits (n+6)%nat s last m SetupOk Total Ready).
Qed.
End X64DriverInstallFold.
