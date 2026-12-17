(** The external numeric checker and the byte-backed reader agree
    through ca_enter. Exactly 24 + 10,901 + 3 instructions reach it.
    The ABI witness could stop sooner if the chosen return PC lies in
    text. Both the full prefix and that short drive are retained. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64ExecutionBound X64NumericExecution X64DriverRomBlock X64DriverCheckAComparison
  X64GuardNumericRun X64GuardNumericSplit X64ReaderAfterGuard X64DriverCheckAHead
  X64StoreNumericImage X64StoreNumericSplit X64ReaderAfterStores
  AguaLAbiLayout AguaLCheckerImage AguaLInitialReaderAbi AguaLNumericChecker
  AguaLCheckerABIResult AguaCheckerTable.
Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64ExecutionBound X64NumericExecution X64DriverRomBlock X64DriverCheckAComparison
  X64GuardNumericRun X64GuardNumericSplit X64ReaderAfterGuard X64DriverCheckAHead
  X64StoreNumericImage X64StoreNumericSplit X64ReaderAfterStores
  AguaLAbiLayout AguaLCheckerImage AguaLInitialReaderAbi AguaLNumericChecker
  AguaLCheckerABIResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverCheckAEnter.
Local Opaque drive numericExecute storesStart checkerTable checkerText FromStores
  FromEnter storeCount enterCount DescriptorState ReadyAtEnter SplitAtEnter.

Theorem mapped_enter b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  InitialSource input pins /\
  exists bound, forall abiBits, exists steps terminal rest mid u,
    (steps <= bound)%nat /\
    drive numericExecute steps (State d (W (1675062 + b))) abiBits = Some (terminal,rest) /\
    CheckerReturn b base size ip pp sp input pins d target terminal /\
    DriverOutcome d target input pins terminal /\
    SplitAtStores b d target abiBits steps terminal rest mid /\
    SplitAtEnter b d target abiBits steps terminal rest mid u /\
    DescriptorState b (machine (storesStart b d target)) u /\
    ReadyAtEnter b d target G sp input pins u /\
    FromEnter b d G base size sp input pins
      (fun y => forall bits, Compared b G input pins terminal y bits) u.
Proof.
  intros Inputs High Bytes Separate G.
  destruct (mapped_head b d target base size ip pp sp input pins extra
    Inputs High Bytes Separate) as [Source [bound ABI]].
  split; [exact Source|]. exists bound. intro abiBits.
  destruct (ABI abiBits) as
    (steps & terminal & rest & mid & Limit & Run & Return & Driver & Head & Stores & Later).
  pose proof (paired_reader b d target base size ip pp sp input pins extra Inputs Stores) as Path.
  destruct (paired_complete _ _ _ _ Path) as (u & Written & Replay).
  destruct (Replay mid) as [Numeric LocalRun].
  exists steps,terminal,rest,mid,u. split; [exact Limit|]. split; [exact Run|].
  split; [exact Return|]. split; [exact Driver|]. split; [exact Head|].
  split.
  - exact (split_stores b d target abiBits steps terminal rest mid u _
      Head Path Numeric LocalRun (proj1 Driver)).
  - split; [exact Written|]. split.
    + exact (reader_at_enter b d target base size ip pp sp input pins extra abiBits mid u
        Inputs (proj1 (proj2 Head)) LocalRun).
    + exact (after_stores b d G base size sp input pins
        (fun y => forall bits, Compared b G input pins terminal y bits)
        (storesStart b d target) mid u mid Later LocalRun).
Qed.
End X64DriverCheckAEnter.
