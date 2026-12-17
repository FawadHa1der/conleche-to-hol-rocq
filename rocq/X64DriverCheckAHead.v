(** Match the first 24 instructions of both executions on the caller's
    stream. The residual custom execution starts at the same state as the
    numeric suffix when the ABI return is after this cut. The independent
    stream in Compared only starts at the later nanon miss. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64ExecutionBound X64NumericExecution X64DriverRomBlock X64DriverCheckAComparison
  X64GuardNumericRun X64GuardNumericSplit X64ReaderAfterGuard
  AguaLAbiLayout AguaLCheckerImage AguaLInitialReaderAbi AguaLNumericChecker
  AguaLCheckerABIResult AguaCheckerTable.
Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64ExecutionBound X64NumericExecution X64DriverRomBlock X64DriverCheckAComparison
  X64GuardNumericRun X64GuardNumericSplit X64ReaderAfterGuard
  AguaLAbiLayout AguaLCheckerImage AguaLInitialReaderAbi AguaLNumericChecker
  AguaLCheckerABIResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverCheckAHead.
Local Opaque drive numericExecute storesStart checkerTable checkerText FromStores.

Theorem mapped_head b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  InitialSource input pins /\
  exists bound, forall abiBits, exists steps terminal rest mid,
    (steps <= bound)%nat /\
    drive numericExecute steps (State d (W (1675062 + b))) abiBits = Some (terminal,rest) /\
    CheckerReturn b base size ip pp sp input pins d target terminal /\
    DriverOutcome d target input pins terminal /\
    SplitAtStores b d target abiBits steps terminal rest mid /\
    StoreInputs (storesStart b d target) /\
    FromStores b d G base size sp input pins
      (fun y => forall bits, Compared b G input pins terminal y bits) (storesStart b d target).
Proof.
  intros Inputs High Bytes Separate G.
  destruct (mapped_comparison b d target base size ip pp sp input pins extra
    Inputs High Bytes Separate) as [Source [bound ABI]].
  split; [exact Source|]. exists bound. intro abiBits.
  destruct (ABI abiBits) as (steps & terminal & rest & Limit & Run & Return & Driver & Trace).
  destruct (split_guard b d target base size ip pp sp input pins extra abiBits steps terminal rest
    Inputs Run (proj1 Driver)) as [mid Cut].
  exists steps,terminal,rest,mid. split; [exact Limit|]. split; [exact Run|].
  split; [exact Return|]. split; [exact Driver|]. split; [exact Cut|].
  pose proof (proj1 (proj2 Cut)) as Guard.
  split.
  - exact (store_inputs b d target base size ip pp sp input pins extra abiBits
      (storesStart b d target) mid Inputs Guard).
  - exact (after_guard b d G base size sp input pins
      (fun y => forall bits, Compared b G input pins terminal y bits)
      abiBits (storesStart b d target) mid Trace Guard).
Qed.
End X64DriverCheckAHead.
