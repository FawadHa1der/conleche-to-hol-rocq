(** Construct the exact phase-B calling convention from the external ABI
    and the ownership/register facts established by the completed phase-A
    call. No new zero-memory or input-buffer condition is imposed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLAbiRelative AguaLAbiArraySlots
  AguaLAbiMemoryFrame AguaLAbiSequentialCall AguaLDriverNextState.
Import ListNotations X64Words X64 X64Memory X64MemoryOwnership
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLAbiRelative AguaLAbiArraySlots
  AguaLAbiMemoryFrame AguaLAbiSequentialCall AguaLDriverNextState.
Unset Implicit Arguments.
Module AguaLDriverSecondCall.
Local Opaque Nat.pow abiSlot driverNextState driverSecondState.
Lemma driver_table_prefix_fits t : abiTabOk t=true -> (2^31<=abiNeed t)%nat.
Proof.
  intro Check; pose proof (@abi_slots_at_least_two t Check); pose proof abi_table_half_slot.
  unfold abiNeed; nia.
Qed.
Local Opaque abiNeed.
Theorem driver_second_call t base size ip pp sp input pins target original d destination :
  abiTabOk t=true -> AbiCall base size ip pp sp input pins target original -> (drvNeed t<=size)%nat ->
  PreservesOwnership (dmem original) (dmem d) -> regs d RSP=address (sp+8) -> regs d R15=address base ->
  SeqCall t base size sp destination (driverSecondState d destination).
Proof.
  intros Check Call Need Own Stack Base.
  assert (Small:(abiNeed t<=size)%nat) by (unfold drvNeed in Need; lia).
  assert (Memory:dmem (driverSecondState d destination)=store 8 (dmem d) (address sp) (U destination))
    by (apply driver_second_memory,Stack).
  constructor.
  - exact Small.
  - exact (call_region_fit Call).
  - rewrite driver_second_register by discriminate; rewrite driver_next_base; exact Base.
  - intros x X; rewrite Memory; apply store_ownership,Own; exists (B 0); apply (call_zero Call).
    pose proof (driver_table_prefix_fits t Check); lia.
  - apply driver_second_stack,Stack.
  - apply driver_second_return,Stack.
  - intros x X; destruct (call_caller Call X) as [Owned [Away _]]; split; [|exact Away].
    rewrite Memory; apply store_ownership,Own,Owned.
  - exact (call_stack_room Call).
  - exact (call_stack_fit Call).
Qed.
Print Assumptions driver_second_call.
End AguaLDriverSecondCall.
