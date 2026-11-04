(** The trampoline calls from exactly stackHigh, before any language
    return word exists. This derives ownership and the first FrameBounds
    from the actual CALL push, without assuming a fictitious old frame. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64Frames X64FullFrame X64CallHoare
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalPoolPost AguaLStatementPost
  AguaLProtectedMemory AguaLPhysicalCallPush.
Import X64Words X64 X64Memory X64MemoryOwnership X64Frames X64FullFrame X64CallHoare
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalPoolPost AguaLStatementPost
  AguaLProtectedMemory AguaLPhysicalCallPush.
Set Implicit Arguments.
Module AguaLEntryCallPush.
Lemma entry_call_room G d : U (regs d RSP)=Z.of_nat (stackHigh G) -> (stackLow G+8<=stackHigh G)%nat -> CallRoom G d.
Proof. intros SP Room; unfold CallRoom; rewrite SP,Nat2Z.id; exact Room. Qed.
Theorem entry_call_region G d q : U (regs d RSP)=Z.of_nat (stackHigh G) -> (stackLow G+8<=stackHigh G)%nat ->
  region (callSP d) 8 q -> InStack G (Z.to_nat (U q)).
Proof.
  intros SP Room [b [Byte Eq]]; subst q.
  rewrite (@call_byte_unsigned G d b (@entry_call_room G d SP Room) Byte),SP; unfold InStack; lia.
Qed.
Theorem entry_call_owned G m d : MemRel G m (dmem d) -> U (regs d RSP)=Z.of_nat (stackHigh G) ->
  (stackLow G+8<=stackHigh G)%nat -> exists old,load 8 (dmem d) (callSP d)=Some old.
Proof.
  intros Memory SP Room; apply load_owned; intros b Byte; rewrite <-(address_coordinate (offset (callSP d) b)).
  apply (mem_stack Memory); eapply entry_call_region; [exact SP|exact Room|exists b; split; [exact Byte|reflexivity]].
Qed.
Theorem entry_call_push G m d next : LayoutOk G -> MemRel G m (dmem d) ->
  U (regs d RSP)=Z.of_nat (stackHigh G) -> (stackLow G+8<=stackHigh G)%nat ->
  MemRel G m (dmem (callState d next)) /\ FrameBounds G (callState d next) 0.
Proof.
  intros L Memory SP Room; split.
  - eapply physical_memory_full_frame; [exact L|exact Memory| |apply call_effects|apply call_keeps].
    intros q Q; eapply entry_call_region; eassumption.
  - unfold FrameBounds,frameTop; rewrite call_stack,(@call_sp_unsigned G d (@entry_call_room G d SP Room)),SP; lia.
Qed.
Print Assumptions entry_call_push.
End AguaLEntryCallPush.
