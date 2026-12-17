(** Lift the actual error PCs of the reserved-name calls to both checker
    programs. Exhaustion remains a distinct machine observation. All
    continuations keep the very same start state and choice stream. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CheckerCallBytes X64CheckAPinBytes X64DriverRomLs X64ReservedCall
  X64ReservedTrace X64DriverCheckAReturn X64DriverCheckAComplete
  AguaL AguaLStatementContract AguaCheckerInlinedData.
Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CheckerCallBytes X64CheckAPinBytes X64DriverRomLs X64ReservedCall
  X64ReservedTrace X64DriverCheckAReturn X64DriverCheckAComplete
  AguaLStatementContract.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CheckAReservedStops.
Local Opaque drive numericExecute fullCall AguaCheckerInlinedData0001.

Lemma stopped_run b G input pins y bits n final tail :
  drive numericExecute n y bits = Some (final,tail) ->
  Stopped b input pins final -> Outcome b G input pins y bits.
Proof.
  intros Trace Stop. exists n,final,tail. split; [exact Trace|left; exact Stop].
Qed.

Lemma plain_stop b input pins extra final e :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  pc final = pinErrorPC b -> PlainError e ->
  fullCall input pins = AguaL.Error e -> Stopped b input pins final.
Proof.
  intros Fit Prefix PC Plain Error.
  right. exists e. split; [exact (proj1 Plain)|].
  split; [left; exact (conj PC Plain)|].
  exact (reserved_error input pins extra final e Fit Prefix (proj1 Plain) Error).
Qed.

Lemma abort_stop b input pins extra final :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  pc final = W (b + 1763554) ->
  fullCall input pins = AguaL.Error (AguaL.Aborted (regs (machine final) RBX)) ->
  Stopped b input pins final.
Proof.
  intros Fit Prefix PC Error.
  right. exists (AguaL.Aborted (regs (machine final) RBX)). split; [discriminate|].
  split; [right; exact (conj PC eq_refl)|].
  exact (reserved_error input pins extra final (AguaL.Aborted (regs (machine final) RBX))
    Fit Prefix ltac:(discriminate) Error).
Qed.

Lemma finished_stop b G input pins extra s final :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  Finished b G input pins s final -> Stopped b input pins final.
Proof.
  intros Fit Prefix [_ [[PC [e [Error Plain]]]|[[PC SourceAbort]|Fuel]]].
  - exact (plain_stop b input pins extra final e Fit Prefix PC Plain Error).
  - exact (abort_stop b input pins extra final Fit Prefix PC SourceAbort).
  - left. exact Fuel.
Qed.

(** A width failure jumps directly to ca_error with source Aborted 0.
    The exhausted guard and the callee's own resource stop both jump to
    ca_exhausted. The continuation is needed only on the actual return. *)
Lemma guarded_outcome b G input pins extra y bits j reload dest ret f fd k
    (continue : ResumeAt) prefix u rest h :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  (forall n v last m, continue n v last m -> Outcome b G input pins y bits) ->
  Leg b G input pins y bits j reload dest ret f fd k continue prefix u rest h ->
  Outcome b G input pins y bits.
Proof.
  intros Fit Prefix Next (ticks & s & last & _ & Whole & Cases).
  destruct Cases as [[_ [Reject Error]]|[[_ Empty]|[_ [_ More]]]].
  - destruct Reject as [_ [_ [PC _]]].
    exact (stopped_run b G input pins y bits (prefix+ticks)%nat s last Whole
      (plain_stop b input pins extra s (AguaL.Aborted (W 0)) Fit Prefix PC
        (proj2 (plain_abort (W 0)) eq_refl) Error)).
  - destruct Empty as [_ [_ [_ [Fuel _]]]].
    exact (stopped_run b G input pins y bits (prefix+ticks)%nat s last Whole (or_introl Fuel)).
  - destruct More as (limit & steps & final & remaining & _ & _ & _ & Total & _ & _ & Branch).
    destruct Branch as [Stop|(vs & m & _ & _ & _ & _ & Done)].
    + exact (stopped_run b G input pins y bits (prefix+ticks+steps)%nat final remaining Total
        (finished_stop b G input pins extra s final Fit Prefix Stop)).
    + exact (Next (prefix+ticks+steps)%nat final remaining m Done).
Qed.
End X64CheckAReservedStops.
