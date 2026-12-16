(** Apply the concrete queue theorem to the acceptance branch obtained
    from the linked image, retaining its exact machine state. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64CallerExecution X64OutputBytes
  AguaLELFSourceOutput AguaLELFWorkerSelection AguaLPendingInstalledCheck.
Import X64Words X64 X64CallerExecution X64OutputBytes AguaLELFSourceOutput
  AguaLPendingInstalledCheck.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFInstalledQueue.

Theorem accepted input pins final out l :
  AguaLELFWorkerSelection.Report input pins final out l -> AcceptRequest out ->
  regs (machine final) RDX <> W 1 /\
  exists m count last, InstalledQueue input pins m count last.
Proof.
  intros [_ [Forward _]] Accept.
  destruct (Forward Accept) as (Result & m & count & last & Selected).
  split; [exact Result|]. exists m,count,last.
  exact (AguaLPendingInstalledCheck.installed _ _ _ _ _ Selected).
Qed.

End AguaLELFInstalledQueue.
Print Assumptions AguaLELFInstalledQueue.accepted.
