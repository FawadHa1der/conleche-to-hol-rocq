(** Extract the physical driver state from the compiled phase-A return.
    Saved registers and saved words refer back to the external caller,
    and ownership carries through both entry stores and the compiler. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64MemoryOwnership X64CallHoare
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues
  AguaLAbiDriverMask AguaLExternalMask AguaLTrampolineExit AguaLDriverSavedWords
  AguaLDriverEntry AguaLDriverEntryState AguaLDriverFirstState AguaLDriverFirstCall.
Import ListNotations X64Words X64 X64MemoryOwnership X64CallHoare
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues
  AguaLAbiDriverMask AguaLExternalMask AguaLTrampolineExit AguaLDriverSavedWords
  AguaLDriverEntry AguaLDriverEntryState AguaLDriverFirstState AguaLDriverFirstCall.
Unset Implicit Arguments.
Module AguaLDriverFirstReturned.
Record DriverPreserved t base sp original target d : Prop := {
  driver_preserved_stack : regs d RSP=address (sp+8);
  driver_preserved_base : regs d R15=address base;
  driver_preserved_rbx : regs d RBX=regs original RBX;
  driver_preserved_r12 : regs d R12=regs original R12;
  driver_preserved_r13 : regs d R13=regs original R13;
  driver_preserved_r14 : regs d R14=regs original R14;
  driver_preserved_rbp : regs d RBP=regs original RBP;
  driver_preserved_words : DriverWords t base (regs original R15) target (dmem d);
  driver_preserved_ownership : PreservesOwnership (dmem original) (dmem d)
}.
Lemma driver_first_r15 d need target destination :
  regs (driverFirstState d need target destination) R15=regs d R8.
Proof. unfold driverFirstState; rewrite call_register by discriminate; exact (proj1 (driver_ready_registers d need target)). Qed.
Local Opaque Nat.pow abiSlot abiNeed driverEntryReady driverFirstState.
Theorem driver_first_preserved t base size ip pp sp input pins target original destination r d :
  AbiCall base size ip pp sp input pins target original -> (drvNeed t<=size)%nat ->
  Returned (abiLayout t base ip (List.length input) pp (List.length pins)) sp
    (driverFirstState original (address (abiNeed t)) target destination) r d ->
  MemoryOn (DriverSavedMask t base)
    (dmem (driverFirstState original (address (abiNeed t)) target destination)) (dmem d) ->
  DriverPreserved t base sp original target d.
Proof.
  intros Call Need Return Memory.
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers Call)) as Base.
  constructor.
  - exact (returned_stack Return).
  - rewrite (returned_r15 Return),driver_first_r15; exact Base.
  - rewrite (returned_rbx Return),driver_first_register by discriminate; reflexivity.
  - rewrite (returned_r12 Return),driver_first_register by discriminate; reflexivity.
  - rewrite (returned_r13 Return),driver_first_register by discriminate; reflexivity.
  - rewrite (returned_r14 Return),driver_first_register by discriminate; reflexivity.
  - rewrite (returned_rbp Return),driver_first_register by discriminate; reflexivity.
  - eapply driver_words_frame; [exact Memory|eapply driver_first_saved; eassumption].
  - eapply ownership_trans; [exact (@driver_first_ownership t original base target destination Base)|exact (mask_owns Memory)].
Qed.
Print Assumptions driver_first_preserved.
End AguaLDriverFirstReturned.
