(** Initial allocation checking changes only RAX and flags. An external
    compiler/driver return relative to that guarded state therefore restores
    exactly the original caller's saved-register contract. *)
From ConLeche Require Import X64 AguaLTrampolineExit AguaLDriverGuard.
Import X64 AguaLTrampolineExit AguaLDriverGuard.
Unset Implicit Arguments.
Module AguaLDriverGuardReturned.
Theorem driver_guard_returned G sp original need target result s :
  ReturnedAt G sp (driverGuardState need original) target result s -> ReturnedAt G sp original target result s.
Proof.
  intros [PC Return]; split; [exact PC|].
  destruct Return; constructor; try assumption; rewrite <-driver_guard_register by discriminate; assumption.
Qed.
Print Assumptions driver_guard_returned.
End AguaLDriverGuardReturned.
