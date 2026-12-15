(** A scalar success leaves an observable heap related to the actual
    last L phase. The dispatcher's singleton result projection preserves
    the heap of check_a for an immediate return, and of check_b for a
    marked handoff. The result here concerns the final state only. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLTable AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLAbiLayout AguaLAbiSequential AguaLTrampolineExit
  AguaLCompilerOutcome AguaLStatementContract
  AguaLDriverSource AguaLDriverSuccess AguaLModeDispatch AguaLDriverObservation
  AguaLLoadedDriver AguaLNumericChecker AguaLDriverPhases AguaCheckerTable
  AguaCheckerCompleteDriverExecution AguaCheckerDriverAcceptance.
Import ListNotations X64Words X64 AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiSequential AguaLTrampolineExit AguaLDriverSource
  AguaLDriverSuccess AguaLModeDispatch AguaLDriverObservation
  AguaLLoadedDriver AguaLNumericChecker AguaLDriverPhases.
Unset Implicit Arguments.
Module AguaLDriverPhaseHeap.
Local Opaque checkerTable checkerDriverFirst checkerDriverSecond checkerDriverResult
  phaseA phaseB phases.

Definition returnLayout base ip pp input pins :=
  DriverLayout (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
    (seqLayout checkerTable base 240 241 242 132) (checkerDriverFirst input pins).

Lemma phase_memory G input pins d :
  (0 < nres (layoutTable G))%nat ->
  AguaLCompilerOutcome.ProgramOutcome G (checkerDriverResult input pins) d ->
  regs d RDX = W 0 ->
  exists values m, phases input pins = AguaL.Ok (values,m) /\
    regs d RAX = hd (W 0) values /\ MemRel G m (dmem d).
Proof.
  intros Count Outcome Status.
  destruct (driver_successful_word G _ d Count Outcome Status)
    as (observed & m & Run & Head & Live).
  rewrite dispatch in Run.
  destruct (proj1 (AguaLDriverPhases.success (phases input pins) (regs d RAX) m)
    (ex_intro _ observed (conj Run (eq_sym Head)))) as [values [Result Word]].
  exists values,m. exact (conj Result (conj (eq_sym Word) Live)).
Qed.

Definition Reply base ip pp input pins d :=
  regs d RDX = W 1 \/
  (regs d RDX = W 0 /\
    exists values m, phases input pins = AguaL.Ok (values,m) /\
      regs d RAX = hd (W 0) values /\
      MemRel (returnLayout base ip pp input pins) m (dmem d)) \/
  (regs d RDX = W 2 /\
    exists e, phases input pins = AguaL.Error e /\ e <> AguaL.OutOfFuel /\
      regs d RAX = AguaLStatementContract.errorCode e).

Theorem checker_reply bias base size ip pp sp input pins original target s :
  CheckerReturn bias base size ip pp sp input pins original target s ->
  Reply base ip pp input pins (machine s).
Proof.
  intros [[_ [[_ Return] _]] [_ [Report _]]].
  destruct Report as [Decline|[[Status _]|[Status (e & Error & Live & Word)]]].
  - left. exact Decline.
  - right. left. split; [exact Status|].
    assert (Count : (0 < nres (layoutTable (returnLayout base ip pp input pins)))%nat).
    { unfold returnLayout. apply driver_layout_cases; exact checker_driver_result_count. }
    exact (phase_memory _ input pins _ Count (returned_outcome Return) Status).
  - right. right. split; [exact Status|]. exists e. split; [|exact (conj Live Word)].
    rewrite dispatch in Error.
    exact (proj1 (AguaLDriverPhases.failure _ _) Error).
Qed.

End AguaLDriverPhaseHeap.
Print Assumptions AguaLDriverPhaseHeap.phase_memory.
Print Assumptions AguaLDriverPhaseHeap.checker_reply.
