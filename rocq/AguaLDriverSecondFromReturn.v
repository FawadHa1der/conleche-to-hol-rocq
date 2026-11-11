(** Phase-B inputs derived from the proved first compiled return. The
    status-zero branch supplies a real source heap, and the actual CALL
    preserves its representation and the original caller's saved words. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64MemoryOwnership AguaL
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall AguaLAbiSequentialCall
  AguaLCompilerOutcome AguaLDriverSavedWords AguaLDriverNextState AguaLDriverSecondCall
  AguaLDriverSecondMemory AguaLDriverFirstReturned AguaLDriverSuccess.
Import ListNotations X64Words X64 X64MemoryOwnership
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall AguaLAbiSequentialCall
  AguaLCompilerOutcome AguaLDriverSavedWords AguaLDriverNextState AguaLDriverSecondCall
  AguaLDriverSecondMemory AguaLDriverFirstReturned AguaLDriverSuccess.
Unset Implicit Arguments.
Module AguaLDriverSecondFromReturn.
Local Opaque Nat.pow abiSlot abiNeed driverNextState driverSecondState.
Theorem driver_second_from_success t base size ip pp sp input pins target original d destination r :
  abiTabOk t=true -> AbiCall base size ip pp sp input pins target original -> (drvNeed t<=size)%nat ->
  LayoutOk (abiLayout t base ip (List.length input) pp (List.length pins)) ->
  DriverPreserved t base sp original target d ->
  ProgramOutcome (abiLayout t base ip (List.length input) pp (List.length pins)) r d -> regs d RDX=W 0 ->
  exists vs m,r=AguaL.Ok (vs,m) /\
    SeqCall t base size sp destination (driverSecondState d destination) /\
    MemRel (abiLayout t base ip (List.length input) pp (List.length pins)) m
      (dmem (driverSecondState d destination)) /\
    DriverWords t base (regs original R15) target (dmem (driverSecondState d destination)).
Proof.
  intros Check Call Need Layout Preserved Outcome Status.
  destruct (driver_successful_result _ r d Outcome Status) as [vs [m [Run [Results Memory]]]].
  exists vs,m; split; [exact Run|split; [|split]].
  - eapply driver_second_call; [exact Check|exact Call|exact Need|
      exact (driver_preserved_ownership _ _ _ _ _ _ Preserved)|
      exact (driver_preserved_stack _ _ _ _ _ _ Preserved)|exact (driver_preserved_base _ _ _ _ _ _ Preserved)].
  - eapply driver_second_heap; [exact Check|exact Call|exact Need|exact Layout|exact Memory|
      exact (driver_preserved_stack _ _ _ _ _ _ Preserved)].
  - eapply driver_second_saved; [exact Call|exact Need|
      exact (driver_preserved_stack _ _ _ _ _ _ Preserved)|exact (driver_preserved_words _ _ _ _ _ _ Preserved)].
Qed.
Print Assumptions driver_second_from_success.
End AguaLDriverSecondFromReturn.
