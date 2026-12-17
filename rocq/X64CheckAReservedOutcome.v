(** From the call of intern_ls, reduce all three guarded sibling
    calls to the check_a suffix. Nothing assumes any of the calls
    returns successfully, or that a computed handle fits in 32 bits. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CheckerCallBytes X64InternCallBytes X64DriverRomBlock X64ReservedTrace
  X64RomLsCall X64CheckAReturned X64CheckAPair X64DriverCheckAComplete
  X64CheckAReservedStops AguaLAbiLayout AguaCheckerTable AguaCheckerInlinedData.
Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CheckerCallBytes X64InternCallBytes X64DriverRomBlock X64ReservedTrace
  X64RomLsCall X64CheckAReturned X64CheckAPair X64DriverCheckAComplete
  X64CheckAReservedStops AguaLAbiLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CheckAReservedOutcome.
Local Opaque drive numericExecute checkerTable AguaCheckerInlinedData0001.

Lemma reader_bounds b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  Z.of_nat (List.length pins) < wordModulus /\ pins = AguaCheckerInlinedData0001 ++ extra.
Proof.
  intros Inputs. unfold ReaderInputs in Inputs.
  destruct Inputs as (_ & _ & _ & Length & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Prefix & _).
  split; [|exact Prefix]. unfold halfModulus in Length. unfold wordModulus. lia.
Qed.

Lemma calls_outcome b d target base size ip pp sp input pins extra y bits n u rest m :
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReaderInputs b d target base size ip pp sp input pins extra -> Setup b G ->
  ThroughZero b G input pins y bits (afterInternCall b) n u rest m ->
  Outcome b G input pins y bits.
Proof.
  intros G Inputs SetupOk ZeroRun.
  destruct (reader_bounds b d target base size ip pp sp input pins extra Inputs) as [Fit Prefix].
  unfold ThroughZero in ZeroRun.
  refine (guarded_outcome b G input pins extra y bits _ _ _ _ _ _ _ _ n u rest m
    Fit Prefix _ ZeroRun).
  intros n1 u1 rest1 m1 SuccRun. unfold ThroughSucc in SuccRun.
  refine (guarded_outcome b G input pins extra y bits _ _ _ _ _ _ _ _ n1 u1 rest1 m1
    Fit Prefix _ SuccRun).
  intros n2 u2 rest2 m2 SortRun. unfold ThroughSort in SortRun.
  refine (guarded_outcome b G input pins extra y bits _ _ _ _ _ _ _ _ n2 u2 rest2 m2
    Fit Prefix _ SortRun).
  intros n3 u3 rest3 m3 Done.
  exact (reader_return b d target base size ip pp sp input pins extra y bits
    (regs (machine u) RAX) (regs (machine u1) RAX) n3 u3 rest3 m3 Inputs SetupOk Done).
Qed.

Theorem list_outcome b d target base size ip pp sp input pins extra y bits prefix u rest h before :
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReaderInputs b d target base size ip pp sp input pins extra -> Setup b G ->
  ListContinued b G input pins y bits prefix u rest h before ->
  Outcome b G input pins y bits.
Proof.
  intros G Inputs SetupOk (t & ticks & s & last & _ & _ & _ & _ & _ & Whole & Cases).
  destruct Cases as [[_ [_ [_ [Fuel _]]]]|[_ [_ More]]].
  - exact (stopped_run b G input pins y bits (prefix+ticks)%nat s last Whole (or_introl Fuel)).
  - destruct More as (limit & steps & final & remaining & _ & _ & _ & _ & Total & _ & _ & Branch).
    destruct Branch as [Stop|(vs & m & _ & _ & _ & Next)].
    + destruct (reader_bounds b d target base size ip pp sp input pins extra Inputs) as [Fit Prefix].
      exact (stopped_run b G input pins y bits (prefix+ticks+steps)%nat final remaining Total
        (finished_stop b G input pins extra s final Fit Prefix Stop)).
    + exact (calls_outcome b d target base size ip pp sp input pins extra y bits
        (prefix+ticks+steps)%nat final remaining m Inputs SetupOk Next).
Qed.
End X64CheckAReservedOutcome.
