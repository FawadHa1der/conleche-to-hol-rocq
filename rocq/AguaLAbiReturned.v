(** Setup changes only caller-saved registers. The trampoline's six restored
    registers therefore refer to the actual external caller as well. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 AguaLTrampolineExit AguaLAbiSetup AguaLAbiInitialize AguaLAbiTail.
Import X64 AguaLTrampolineExit AguaLAbiSetup AguaLAbiInitialize AguaLAbiTail.
Unset Implicit Arguments.
Module AguaLAbiReturned.
Theorem setup_saved_registers t base inputPointer pinPointer input pins original ready :
  SetupEntered t base inputPointer pinPointer input pins original ready ->
  regs ready R15=regs original R15 /\ regs ready RBX=regs original RBX /\
  regs ready R12=regs original R12 /\ regs ready R13=regs original R13 /\
  regs ready R14=regs original R14 /\ regs ready RBP=regs original RBP.
Proof.
  intros [initialized [Init ->]]; destruct (setup_enter_fields initialized) as [_ [_ [_ [_ Registers]]]].
  repeat split; rewrite Registers by discriminate; apply (initialized_registers Init); discriminate.
Qed.
Theorem returned_setup_caller t base inputPointer pinPointer input pins original ready G sp target result state :
  SetupEntered t base inputPointer pinPointer input pins original ready ->
  ReturnedAt G sp ready target result state -> ReturnedAt G sp original target result state.
Proof.
  intros Entered [PC Result]; split; [exact PC|].
  destruct (setup_saved_registers _ _ _ _ _ _ _ _ Entered) as [R15 [RBX [R12 [R13 [R14 RBP]]]]].
  destruct Result; constructor; congruence.
Qed.
Print Assumptions returned_setup_caller.
End AguaLAbiReturned.
