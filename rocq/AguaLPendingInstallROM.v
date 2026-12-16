(** The ROM bytes used by immediate installation are determined by the
    original phase-A call, even when the prepared state is existential. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLNoByteWrites AguaLAbiLayout
  AguaLAbiInitialHeap AguaLDriverPhases AguaCheckerSourceProgram AguaCheckerTable
  AguaCheckerModeCode AguaCheckerPinStage AguaCheckerPresizePrefix AguaCheckerByteFrame
  AguaCheckerEntryAfterFrontend AguaLPendingMarker AguaLPendingDriver AguaLPendingReady.
Import ListNotations X64Words AguaL AguaLNoByteWrites AguaLAbiLayout AguaLAbiInitialHeap
  AguaLDriverPhases AguaLPendingMarker AguaLPendingDriver.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLPendingInstallROM.

Local Opaque checkerPinROM checkerTable AguaCheckerSourceProgram abiFuelM
  exec invoke step marker W.

Lemma original input pins m count :
  Handoff input pins m count ->
  bytes m 244 = checkerPinROM ++ skipn (List.length checkerPinROM) pins.
Proof.
  intros [Phase _]. unfold phaseA in Phase.
  destruct (checker_arena_entry input pins checkerMode (W 3) abiFuelM
    [W 0] [marker count] m Phase) as (_ & Prefix & _).
  unfold run in Phase.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram abiFuelM)
    "check_a" [W 0] (State (setGlobal (initialHeap checkerTable input pins) checkerMode
      (W 3)) (localsInit []))) as [[values final]|error] eqn:Call; [|discriminate].
  cbn [bind] in Phase. injection Phase as _ Heap. subst m.
  rewrite (checker_source_byte_frame _ _ _ _ _ _ Call 244%nat).
  exact (eq_trans (initial_heap_bytes_pins checkerTable input pins) Prefix).
Qed.

Lemma unchanged : noByteWrites checkerAfterPreparation = true.
Proof. vm_compute. reflexivity. Qed.

Theorem prepared input pins user levels base m count :
  Handoff input pins m count ->
  AguaLPendingReady.Prepared input user levels base m count ->
  exists rest, bytes base 244 = checkerPinROM ++ rest.
Proof.
  intros Hand (names & lists & graph & raw & k & signal & first & last &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Start & Finish & Run).
  pose proof (@step_no_byte_writes AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    checker_source_no_byte_writes (@exec_no_byte_writes AguaCheckerSourceProgram k
      checker_source_no_byte_writes) checkerAfterPreparation first signal last unchanged Run 244%nat)
    as Same.
  rewrite Start, Finish in Same.
  exists (skipn (List.length checkerPinROM) pins).
  exact (eq_trans (eq_sym Same) (original input pins m count Hand)).
Qed.

End AguaLPendingInstallROM.
Print Assumptions AguaLPendingInstallROM.prepared.
