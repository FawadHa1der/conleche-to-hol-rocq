(** Eliminate the successful reserved-return premise. For the loaded
    checker with disjoint text, the existing decoded prefix reaches
    the nanon miss. From there, on EVERY choice stream, the actual
    numeric executor reaches a classified check_a outcome. The text's
    upper bound is explicit. Its lower bound follows from ReaderInputs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64ExecutionBound X64NumericExecution X64CheckerCallBytes X64RomNameBytes
  X64DriverNanonMiss X64DriverRomChild X64DriverRomBlock X64DriverRomStringExit
  X64RomPairFrame X64ReservedTrace X64DriverCheckASlots X64DriverCheckAComplete
  X64CheckAReservedStops X64CheckANamesOutcome
  AguaLAbiLayout AguaLCheckerImage AguaLInitialReaderAbi AguaCheckerTable.
Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64ExecutionBound X64NumericExecution X64CheckerCallBytes X64RomNameBytes
  X64DriverNanonMiss X64DriverRomChild X64DriverRomBlock X64DriverRomStringExit
  X64RomPairFrame X64ReservedTrace X64DriverCheckASlots X64DriverCheckAComplete
  X64CheckAReservedStops X64CheckANamesOutcome
  AguaLAbiLayout AguaLCheckerImage AguaLInitialReaderAbi.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverCheckAMapped.
Local Opaque drive numericExecute checkerText checkerTable.

Lemma reader_setup b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  2633170 + b < wordModulus ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  Setup b (abiLayout checkerTable base ip (List.length input) pp (List.length pins)).
Proof.
  intros Inputs High Separate.
  pose proof (reader_context Inputs) as Ctx.
  constructor.
  - exact (ctx_layout _ _ _ _ _ _ _ _ _ Ctx).
  - exact (abi_stack_size checkerTable base ip (List.length input) pp (List.length pins)).
  - exact (ctx_table _ _ _ _ _ _ _ _ _ Ctx).
  - exact (reader_image_apart b d target base size ip pp sp input pins extra
      Inputs (text_apart _ _ _ _ _ _ _ _ _ Separate)).
  - exact (proj1 (ctx_fits _ _ _ _ _ _ _ _ _ Ctx)).
  - exact High.
Qed.

Lemma trace_outcome b d target base size ip pp sp input pins extra y :
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReaderInputs b d target base size ip pp sp input pins extra -> Setup b G ->
  InitialSource input pins -> ToReservedReturn b G input pins y ->
  forall bits, Outcome b G input pins y bits.
Proof.
  intros G Inputs SetupOk Source Run bits.
  destruct (Run bits) as (w & r & t & v & mid & next & n & final & rest &
    _ & _ & _ & _ & _ & Total & _ & _ & Cases).
  destruct Cases as [[_ Fuel]|[_ Success]].
  - exact (stopped_run b G input pins y bits (245+n)%nat final rest Total (or_introl Fuel)).
  - destruct Success as (out & remaining & s & more & ticks & z & last &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & Whole & _ & _ & Names).
    exact (names_outcome b d target base size ip pp sp input pins extra y bits
      (machine out) ticks z last (245+n+11+8+ticks)%nat Inputs SetupOk Source Whole Names).
Qed.

Theorem mapped_outcome b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  InitialSource input pins /\
  ThroughMiss b d G base size sp input pins
    (fun y => forall bits, Outcome b G input pins y bits).
Proof.
  intros Inputs High Bytes Separate G.
  pose proof (reader_setup b d target base size ip pp sp input pins extra Inputs High Separate)
    as SetupOk.
  destruct (mapped_reserved b d target base size ip pp sp input pins extra
    Inputs (su_low _ _ SetupOk) High Bytes Separate) as [Source Run].
  split; [exact Source|].
  eapply (map_miss b d G base size sp input pins); [|exact Run].
  intros w r t x y _ _ _ _ _ [_ [_ Trace]].
  exact (trace_outcome b d target base size ip pp sp input pins extra y Inputs SetupOk Source Trace).
Qed.
End X64DriverCheckAMapped.
