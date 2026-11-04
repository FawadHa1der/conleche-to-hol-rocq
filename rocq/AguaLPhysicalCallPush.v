(** Physical effect of the real CALL push. The new return-address slot is
    owned stack memory below the caller's RSP; all bytes at or above that
    pointer are unchanged, and the full source heap remains represented. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64Frames X64FullFrame X64Ownership X64CallHoare
  AguaL AguaLStackOwnership AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalPoolPost.
Import X64Words X64 X64Memory X64MemoryOwnership X64Frames X64FullFrame X64Ownership X64CallHoare
  AguaLStackOwnership AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalPoolPost.
Set Implicit Arguments.
Module AguaLPhysicalCallPush.
Definition CallRoom G d := (stackLow G+8<=Z.to_nat (U (regs d RSP)))%nat.
Lemma call_sp_unsigned G d : CallRoom G d -> U (callSP d)=(U (regs d RSP)-8)%Z.
Proof. intro Room; unfold callSP; apply subtract_small; unfold CallRoom in Room; pose proof (U_range (regs d RSP)); lia. Qed.
Lemma call_byte_unsigned G d b : CallRoom G d -> (b<8)%nat -> U (offset (callSP d) b)=(U (regs d RSP)-8+Z.of_nat b)%Z.
Proof.
  intros Room Byte; change (U (offset (sub (regs d RSP) (W (8*Z.of_nat 1))) b)=(U (regs d RSP)-8*Z.of_nat 1+Z.of_nat b)%Z).
  apply frame_byte_unsigned; [unfold CallRoom in Room; pose proof (U_range (regs d RSP)); lia|lia].
Qed.
Lemma call_region_stack G d F : FrameBounds G d F -> CallRoom G d ->
  forall q,region (callSP d) 8 q -> InStack G (Z.to_nat (U q)).
Proof.
  intros Bounds Room q [b [Byte Eq]]; subst q; rewrite (@call_byte_unsigned G d b Room Byte).
  unfold FrameBounds,frameTop,CallRoom,InStack in *; pose proof (U_range (regs d RSP)); lia.
Qed.
Lemma call_keeps d next : Keeps d (callState d next).
Proof. apply store_ownership. Qed.
Theorem call_preserves_above G d next q : CallRoom G d -> (U (regs d RSP)<=U q)%Z ->
  dmem (callState d next) q=dmem d q.
Proof.
  intros Room Above; apply (full_memory (call_effects d next)); intros [b [Byte Eq]]; subst q.
  rewrite (@call_byte_unsigned G d b Room Byte) in Above; lia.
Qed.
Theorem call_owned G m d F : LayoutOk G -> MemRel G m (dmem d) -> FrameBounds G d F -> CallRoom G d ->
  exists old,load 8 (dmem d) (callSP d)=Some old.
Proof.
  intros L Memory Bounds Room; apply load_owned; intros b Byte.
  rewrite <-(address_coordinate (offset (callSP d) b)); apply (mem_stack Memory).
  eapply call_region_stack; [exact Bounds|exact Room|exists b; split; [exact Byte|reflexivity]].
Qed.
Theorem physical_call_push G m d F next : LayoutOk G -> MemRel G m (dmem d) -> FrameBounds G d F -> CallRoom G d ->
  MemRel G m (dmem (callState d next)) /\ FrameBounds G (callState d next) 0.
Proof.
  intros L Memory Bounds Room; split.
  - eapply physical_memory_full_frame; [exact L|exact Memory| |apply call_effects|apply call_keeps].
    intros q Q; eapply call_region_stack; [exact Bounds|exact Room|exact Q].
  - unfold FrameBounds,frameTop; rewrite call_stack,(@call_sp_unsigned G d Room).
    unfold FrameBounds,frameTop,CallRoom in *; pose proof (U_range (regs d RSP)); lia.
Qed.
Print Assumptions physical_call_push.
End AguaLPhysicalCallPush.
