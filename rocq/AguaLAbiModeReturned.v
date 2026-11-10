(** The mode entry and setup modify only caller-saved registers. *)
From ConLeche Require Import X64 AguaLTrampolineExit AguaLAbiModeSetup.
Import X64 AguaLTrampolineExit AguaLAbiModeSetup.
Unset Implicit Arguments.
Module AguaLAbiModeReturned.
Theorem returned_mode_caller t off value original ready G sp target result state :
  ModeSetupEntered t off value original ready -> ReturnedAt G sp ready target result state ->
  ReturnedAt G sp original target result state.
Proof.
  intros Ready [PC Result]; split; [exact PC|].
  pose proof (mode_setup_regs _ _ _ _ _ Ready) as Registers.
  destruct Result; constructor; try assumption; rewrite <-Registers by discriminate; assumption.
Qed.
Print Assumptions returned_mode_caller.
End AguaLAbiModeReturned.
