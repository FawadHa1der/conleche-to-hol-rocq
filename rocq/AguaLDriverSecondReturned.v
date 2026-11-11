(** Recover the original driver state after the compiled sequential call.
    The second CALL and compiler preserve the same external saved words;
    saved registers are traced through the real argument preparation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64MemoryOwnership X64CallHoare
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLAbiDriverMask
  AguaLExternalMask AguaLTrampolineExit AguaLDriverSavedWords AguaLDriverNextState
  AguaLDriverSecondMemory AguaLDriverFirstReturned.
Import ListNotations X64Words X64 X64MemoryOwnership X64CallHoare
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLAbiDriverMask
  AguaLExternalMask AguaLTrampolineExit AguaLDriverSavedWords AguaLDriverNextState
  AguaLDriverSecondMemory AguaLDriverFirstReturned.
Unset Implicit Arguments.
Module AguaLDriverSecondReturned.
Lemma driver_second_preserved_register d destination r : r<>RSP -> r<>RAX -> r<>RDX -> r<>RSI -> r<>R8 ->
  regs (driverSecondState d destination) r=regs d r.
Proof.
  intros SP AX DX SI V8; rewrite driver_second_register by exact SP; apply driver_next_register; assumption.
Qed.
Local Opaque Nat.pow abiSlot abiNeed driverNextState driverSecondState.
Theorem driver_second_preserved t base size ip pp sp input pins target original before destination G r after :
  AbiCall base size ip pp sp input pins target original -> (drvNeed t<=size)%nat ->
  DriverPreserved t base sp original target before ->
  Returned G sp (driverSecondState before destination) r after ->
  MemoryOn (DriverSavedMask t base) (dmem (driverSecondState before destination)) (dmem after) ->
  DriverPreserved t base sp original target after.
Proof.
  intros Call Need Before Return Memory; constructor.
  - exact (returned_stack Return).
  - rewrite (returned_r15 Return),driver_second_preserved_register by discriminate;
      exact (driver_preserved_base _ _ _ _ _ _ Before).
  - rewrite (returned_rbx Return),driver_second_preserved_register by discriminate;
      exact (driver_preserved_rbx _ _ _ _ _ _ Before).
  - rewrite (returned_r12 Return),driver_second_preserved_register by discriminate;
      exact (driver_preserved_r12 _ _ _ _ _ _ Before).
  - rewrite (returned_r13 Return),driver_second_preserved_register by discriminate;
      exact (driver_preserved_r13 _ _ _ _ _ _ Before).
  - rewrite (returned_r14 Return),driver_second_preserved_register by discriminate;
      exact (driver_preserved_r14 _ _ _ _ _ _ Before).
  - rewrite (returned_rbp Return),driver_second_preserved_register by discriminate;
      exact (driver_preserved_rbp _ _ _ _ _ _ Before).
  - eapply driver_words_frame; [exact Memory|].
    eapply driver_second_saved; [exact Call|exact Need|
      exact (driver_preserved_stack _ _ _ _ _ _ Before)|exact (driver_preserved_words _ _ _ _ _ _ Before)].
  - eapply ownership_trans; [|exact (mask_owns Memory)].
    rewrite (driver_second_memory before sp destination (driver_preserved_stack _ _ _ _ _ _ Before)).
    eapply ownership_trans; [exact (driver_preserved_ownership _ _ _ _ _ _ Before)|apply store_ownership].
Qed.
Print Assumptions driver_second_preserved.
End AguaLDriverSecondReturned.
