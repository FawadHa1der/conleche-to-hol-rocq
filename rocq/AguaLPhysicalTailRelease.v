(** The real tail-call ADD releases the frame without a new CALL push.
    The callee reuses the original return word and physical frameTop. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaLCompileFunction AguaLStackFrames
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLProtectedMemory AguaLPhysicalFrame AguaLStatementPost AguaLPhysicalReturnAddress AguaLPhysicalEpilogue.
Import X64Words X64 X64Hoare X64RegFrame AguaLCompileFunction AguaLStackFrames
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLProtectedMemory AguaLPhysicalFrame AguaLStatementPost AguaLPhysicalReturnAddress AguaLPhysicalEpilogue.
Set Implicit Arguments.
Module AguaLPhysicalTailRelease.
Theorem physical_tail_release G d F : LayoutOk G -> FrameBounds G d F ->
  Triple (releaseFrame F) (fun u=>u=d) (fun u=>RegFrame (oneReg RSP) d u /\
    regs u RSP=address (frameTop d F) /\ FrameBounds G u 0 /\ frameTop u 0=frameTop d F).
Proof.
  intros L Bounds; eapply triple_weaken; [intros u Eq; exact Eq| |apply releaseFrame_correct].
  intros u Released; pose proof (rv_value Released) as Stack; rewrite frame_top_address in Stack.
  assert (TopBound:(Z.of_nat (frameTop d F)<wordModulus)%Z).
  { pose proof (@frame_return_bound G d F 0 L Bounds ltac:(lia)); rewrite Nat.add_0_r in H; exact H. }
  assert (Top:frameTop u 0=frameTop d F).
  { unfold frameTop at 1; rewrite Stack,Nat.mul_0_r,Nat.add_0_r,(bounded_coordinate _ TopBound); reflexivity. }
  split; [exact (rv_frame Released)|split; [exact Stack|split; [|exact Top]]].
  unfold FrameBounds; rewrite Top,Stack,(bounded_coordinate _ TopBound); unfold FrameBounds,frameTop in Bounds|-*; lia.
Qed.
Theorem released_tail_post G F d entry u : RegFrame (oneReg RSP) d entry -> frameTop entry 0=frameTop d F ->
  TPost G 0 entry u -> TPost G F d u.
Proof.
  intros Frame Top Post; constructor.
  - rewrite (tp_stack Post),Top; reflexivity.
  - rewrite (tp_caller Post); apply (rf_regs Frame); unfold oneReg; discriminate.
  - rewrite (tp_table Post); apply (rf_regs Frame); unfold oneReg; discriminate.
  - rewrite <-(rf_regs Frame R14 ltac:(unfold oneReg; discriminate)); exact (tp_fuel Post).
  - pose proof (tp_memory Post) as Memory; rewrite Top,(rf_memory Frame) in Memory; exact Memory.
Qed.
Theorem released_error_post G F d entry u : RegFrame (oneReg RSP) d entry -> frameTop entry 0=frameTop d F ->
  GPost G (frameTop entry 0) entry u -> GPost G (frameTop d F) d u.
Proof.
  intros Frame Top Post; constructor.
  - rewrite (gp_caller Post); apply (rf_regs Frame); unfold oneReg; discriminate.
  - pose proof (gp_memory Post) as Memory; rewrite Top,(rf_memory Frame) in Memory; exact Memory.
Qed.
Print Assumptions physical_tail_release.
Print Assumptions released_tail_post.
End AguaLPhysicalTailRelease.
