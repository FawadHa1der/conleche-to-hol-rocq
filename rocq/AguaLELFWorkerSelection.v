(** Exact pending positions at the actual acceptance request. Retain the
    same image, input, final state, dispatch and source failure report. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CallerExecution X64OutputBytes
  AguaLNumericChecker AguaLELFWholeImage AguaLELFSourceOutput AguaLELFOutputRows
  AguaLELFPrintRequest AguaLPendingWorkerSelection.
Import X64Words X64 X64CallerExecution X64OutputBytes AguaLNumericChecker
  AguaLELFWholeImage AguaLELFSourceOutput AguaLELFOutputRows AguaLPendingWorkerSelection.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFWorkerSelection.

Local Opaque W U filePins.

Definition Report input pins final out l :=
  RowReport input pins final out l /\
  (AcceptRequest out <-> regs (machine final) RDX <> W 1 /\
    exists m count last, Selection input pins m count last).

Theorem request image value input mode rs d :
  AguaLELFPrintRequest.Image image ->
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  AguaLELFPrintRequest.Run image value input mode rs d
    (fun _ final _ out l => Report input (filePins image) final out l).
Proof.
  intros Image Space Few.
  assert (Small : Z.of_nat (List.length input) < halfModulus)
    by (unfold halfModulus; lia).
  refine (AguaLELFPrintRequest.request image value input mode rs d _ Image Space Few _).
  intros initial final branch out l Source.
  split; [exact (row_report _ _ _ _ _ _ _ Small Source)|].
  rewrite <- (completed input (filePins image) Small).
  exact (proj1 (proj2 (proj2 Source))).
Qed.

End AguaLELFWorkerSelection.
Print Assumptions AguaLELFWorkerSelection.request.
