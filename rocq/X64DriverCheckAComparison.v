(** Compare two already-proved executions by their common source.
    The whole ABI execution starts at ca_start and returns to target.
    ThroughMiss uses the decoded prefix followed by the numeric suffix.
    The two streams are quantified independently. No identification of
    a prefix of one execution with a prefix of the other is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64ExecutionBound X64NumericExecution X64DriverNanonMiss X64DriverRomChild
  X64DriverRomBlock X64ReservedTrace X64DriverCheckAReturn X64DriverCheckAComplete
  X64DriverCheckAMapped X64CheckAComparison AguaLAbiLayout AguaLCheckerImage
  AguaLInitialReaderAbi AguaLNumericChecker AguaLCheckerABIResult AguaLDriverObservation
  AguaCheckerTable AguaCheckerCompleteDriverExecution.
Import X64Words X64 X64SetupStoreBytes X64TextImage X64ExecutionBound X64NumericExecution
  X64DriverNanonMiss X64DriverRomChild X64DriverRomBlock X64ReservedTrace
  X64DriverCheckAReturn X64DriverCheckAComplete X64DriverCheckAMapped X64CheckAComparison
  AguaLAbiLayout AguaLCheckerImage AguaLInitialReaderAbi AguaLNumericChecker
  AguaLCheckerABIResult AguaLDriverObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverCheckAComparison.
Local Opaque drive numericExecute checkerText checkerTable checkerDriverResult.

Definition Compared b G input pins terminal y bits :=
  exists n u tail, drive numericExecute n y bits = Some (u,tail) /\
    (Stopped b input pins u \/ exists m, Normal b G input pins m u) /\
    Agreement b input pins u (machine terminal).

Lemma compare_outcome b G input pins terminal y bits :
  SourceReply (checkerDriverResult input pins) (machine terminal) ->
  Outcome b G input pins y bits -> Compared b G input pins terminal y bits.
Proof.
  intros Reply (n & u & tail & Run & Cases).
  exists n,u,tail. split; [exact Run|]. split; [exact Cases|].
  exact (compare_reply b G input pins u (machine terminal) Reply Cases).
Qed.

Theorem mapped_comparison b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  InitialSource input pins /\
  exists bound, forall abiBits, exists steps terminal rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State d (W (1675062 + b))) abiBits = Some (terminal,rest) /\
    CheckerReturn b base size ip pp sp input pins d target terminal /\
    DriverOutcome d target input pins terminal /\
    ThroughMiss b d G base size sp input pins
      (fun y => forall bits, Compared b G input pins terminal y bits).
Proof.
  intros Inputs High Bytes Separate G.
  destruct (mapped_outcome b d target base size ip pp sp input pins extra Inputs High Bytes Separate)
    as [Source Run].
  pose proof (reader_setup b d target base size ip pp sp input pins extra Inputs High Separate)
    as SetupOk.
  destruct Inputs as [Call _].
  destruct (checker_finite_execution b base size ip pp sp input pins target d
    (su_low _ _ SetupOk) High Bytes Separate Call) as [bound ABI].
  split; [exact Source|]. exists bound. intro abiBits.
  destruct (ABI abiBits) as (steps & terminal & rest & Limit & Trace & Return).
  exists steps,terminal,rest. split; [exact Limit|]. split; [exact Trace|].
  split; [exact Return|]. split.
  - exact (driver_outcome b base size ip pp sp input pins d target terminal Call Return).
  - pose proof (proj1 (proj2 (proj2 Return))) as Reply.
    eapply (map_miss b d G base size sp input pins); [|exact Run].
    intros w r t x y _ _ _ _ _ Path bits.
    exact (compare_outcome b G input pins terminal y bits Reply (Path bits)).
Qed.
End X64DriverCheckAComparison.
