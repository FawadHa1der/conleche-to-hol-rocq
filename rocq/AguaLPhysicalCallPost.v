(** Transfer physical callee posts back across the real CALL push. Return
    restores the original caller RSP; errors preserve caller memory even
    though they need not restore RSP. All byte ownership is retained. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64FullFrame X64CallHoare AguaLPhysicalLayout AguaLPhysicalFrame
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalCallPush.
Import X64Words X64 X64Frames X64FullFrame X64CallHoare AguaLPhysicalLayout AguaLPhysicalFrame
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalCallPush.
Set Implicit Arguments.
Module AguaLPhysicalCallPost.
Local Opaque callState.
Lemma call_top_le G d next F : CallRoom G d -> (frameTop (callState d next) 0<=frameTop d F)%nat.
Proof.
  intro Room; unfold frameTop; rewrite call_stack,(@call_sp_unsigned G d Room).
  pose proof (U_range (regs d RSP)); lia.
Qed.
Theorem call_push_pres G d next F : FrameBounds G d F -> CallRoom G d ->
  Pres G (frameTop d F) (dmem d) (dmem (callState d next)).
Proof.
  intros Bounds Room; eapply pres_of_frame; [apply call_keeps|apply call_effects|].
  intros q [b [Byte Eq]]; subst q; unfold WritableAddress; rewrite (@call_byte_unsigned G d b Room Byte).
  unfold Writable; left; unfold CallRoom,frameTop in *; pose proof (U_range (regs d RSP)); lia.
Qed.
Lemma return_stack_value sp out : (8<=U sp)%Z ->
  Z.to_nat (U out)=(Z.to_nat (U sp-8)+8)%nat -> out=sp.
Proof. intros Room Eq; apply U_injective; pose proof (U_range sp); pose proof (U_range out); lia. Qed.
Lemma called_return_stack G d next u : CallRoom G d -> TPost G 0 (callState d next) u -> regs u RSP=regs d RSP.
Proof.
  intros Room Returned; pose proof (tp_stack Returned) as SP; unfold frameTop in SP; rewrite call_stack,(@call_sp_unsigned G d Room) in SP.
  eapply return_stack_value; [unfold CallRoom in Room; pose proof (U_range (regs d RSP)); lia|].
  rewrite Nat.mul_0_r,Nat.add_0_r in SP; exact SP.
Qed.
Theorem call_return_post G d next u F : FrameBounds G d F -> CallRoom G d ->
  TPost G 0 (callState d next) u -> SPost G F d u.
Proof.
  intros Bounds Room Returned.
  assert (SP:regs u RSP=regs d RSP) by (eapply called_return_stack; [exact Room|exact Returned]).
  assert (BP:regs u RBP=regs d RBP).
  { exact (eq_trans (tp_caller Returned) (@call_register d next RBP ltac:(discriminate))). }
  assert (TB:regs u R15=regs d R15).
  { exact (eq_trans (tp_table Returned) (@call_register d next R15 ltac:(discriminate))). }
  assert (Fuel:(U (regs u R14)<=U (regs d R14))%Z).
  { pose proof (tp_fuel Returned) as Fuel; rewrite (@call_register d next R14 ltac:(discriminate)) in Fuel; exact Fuel. }
  assert (Memory:Pres G (frameTop d F) (dmem d) (dmem u)).
  { eapply pres_trans; [apply call_push_pres; [exact Bounds|exact Room]|].
    eapply pres_mono; [exact (tp_memory Returned)|apply call_top_le with (G:=G),Room]. }
  exact (@Build_SPost G F d u SP BP TB Fuel Memory).
Qed.
Theorem call_error_post G d next u F : FrameBounds G d F -> CallRoom G d ->
  GPost G (frameTop (callState d next) 0) (callState d next) u -> GPost G (frameTop d F) d u.
Proof.
  intros Bounds Room Failed; constructor.
  - rewrite (gp_caller Failed); apply call_register; discriminate.
  - eapply pres_trans; [apply call_push_pres; [exact Bounds|exact Room]|].
    eapply pres_mono; [exact (gp_memory Failed)|apply call_top_le with (G:=G),Room].
Qed.
Print Assumptions call_return_post.
Print Assumptions call_error_post.
End AguaLPhysicalCallPost.
