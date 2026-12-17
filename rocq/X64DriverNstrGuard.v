(** Split the actual compiled call at its first successfully allocated
    frame. The residual run shares the original final state, passes the
    unused choice bits to the suffix, and starts after exactly five ticks.
    Later fuel/stack exhaustion remains an admissible exit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64CodeOverlay X64InternalImage X64ExecutionBound X64NumericExecution X64MainMoves
  X64DriverNanonMiss X64DriverRomChild X64DriverRomBlock X64DriverRomStringCall
  X64DriverRomStringExit X64RomStringCallRun X64InternalNstr X64NumericPrefix
  X64NstrGuard AguaLAbiLayout AguaLCheckerImage AguaCheckerTable.
Import X64Words X64 X64SetupStoreBytes X64TextImage X64CodeOverlay X64InternalImage
  X64ExecutionBound X64NumericExecution X64MainMoves X64DriverNanonMiss
  X64DriverRomChild X64DriverRomBlock X64DriverRomStringCall X64DriverRomStringExit
  X64RomStringCallRun X64InternalNstr X64NumericPrefix X64NstrGuard
  AguaLAbiLayout AguaLCheckerImage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverNstrGuard.
Local Opaque checkerText checkerTable.

Lemma split_guard b G input pins origin v steps bits final rest :
  0 <= b -> 2633170 + b < wordModulus ->
  LoadedImage (checkerImage b) (dmem (machine v)) ->
  StringEntryResult b G input pins origin v ->
  drive numericExecute steps v bits = Some (final,rest) ->
  NstrExit b G input pins v final ->
  GuardResult b G input pins v (afterGuard b G v) /\
  exists mid n, steps = (5+n)%nat /\
    drive numericExecute 5 v bits = Some (afterGuard b G v,mid) /\
    drive numericExecute n (afterGuard b G v) mid = Some (final,rest).
Proof.
  intros Low High Loaded Entry Run Exit.
  destruct (concrete_guard b G input pins origin v Low High Loaded Entry)
    as [Path Result].
  split; [exact Result|].
  exact (split_prefix _ _ _ _ Path steps bits final rest Run
    (exit_stops b G input pins v final Exit)).
Qed.

Definition GuardTrace b G input pins y :=
  forall bits, exists w r t v mid next remaining final rest,
    NumericStringCall b G input pins w r t y bits v mid /\
    drive numericExecute 5 v mid = Some (afterGuard b G v,next) /\
    GuardResult b G input pins v (afterGuard b G v) /\
    drive numericExecute remaining (afterGuard b G v) next = Some (final,rest) /\
    drive numericExecute (245 + remaining) y bits = Some (final,rest) /\
    NstrExit b G input pins v final.

Theorem mapped_string_guard b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ThroughMiss b d G base size sp input pins (GuardTrace b G input pins).
Proof.
  intros Inputs Low High Bytes Separate G.
  pose proof (mapped_string_body b d target base size ip pp sp input pins extra
    Inputs Low High Bytes Separate) as Traces.
  unfold ThroughBlock in Traces.
  eapply (map_miss b d G base size sp input pins); [|exact Traces].
  intros w0 r0 t0 x y _ _ _ _ _ Earlier bits.
  destruct (Earlier bits) as [w [r [t [v [mid [Call [Keep [bound Body]]]]]]]].
  destruct (Body mid) as [steps [final [rest [_ [Drive Exit]]]]].
  pose proof (entry_image (checkerImage b) base size ip _ pp _ sp d v
    (text_loaded _ _ _ Bytes) (text_apart _ _ _ _ _ _ _ _ _ Separate) Keep) as Loaded.
  destruct (split_guard b G input pins (machine w) v steps mid final rest Low High Loaded
    (sc_result _ _ _ _ _ _ _ _ _ _ _ Call) Drive Exit)
    as [Result [next [remaining [Count [Head Tail]]]]].
  subst steps. exists w,r,t,v,mid,next,remaining,final,rest.
  split; [exact Call|]. split; [exact Head|]. split; [exact Result|].
  split; [exact Tail|]. split; [|exact Exit].
  exact (drive_more numericExecute 240 (5+remaining)%nat y bits v mid final rest
    (sc_drive _ _ _ _ _ _ _ _ _ _ _ Call) Drive).
Qed.
End X64DriverNstrGuard.
Print Assumptions X64DriverNstrGuard.split_guard.
Print Assumptions X64DriverNstrGuard.mapped_string_guard.
