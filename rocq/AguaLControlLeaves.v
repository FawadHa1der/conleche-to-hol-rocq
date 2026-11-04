(** Concrete data and break code satisfy the protected continuation
    contract. Break keeps the reachable empty fact map, never None. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64Layout X64Hoare X64BranchHoare X64JumpHoare AguaL AguaLBce AguaLCompileContext AguaLCompileStmt
  AguaLFramedState AguaLStatementPost AguaLPhysicalNormal AguaLControlFrame AguaLControlContract.
Import X64 X64Layout X64Hoare X64BranchHoare X64JumpHoare AguaLBce AguaLCompileContext AguaLCompileStmt
  AguaLFramedState AguaLStatementPost AguaLPhysicalNormal AguaLControlFrame AguaLControlContract.
Set Implicit Arguments.
Module AguaLControlLeaves.
Theorem normal_control G c path p fuel l d F budget s : PhysicalNormal G c path p fuel l d F budget s ->
  ControlRefines G c path p fuel l d F budget s.
Proof.
  intros Correct prog h k K Code Conts; unfold PhysicalNormal in Correct.
  destruct (AguaL.step p (AguaL.exec p fuel) s l) as [[signal last]|err] eqn:Run.
  - destruct Correct as [Signal Correct]; subst signal; eapply Correct; [exact Code|reflexivity|].
    intros u [State Post]; eapply control_normal; [exact Conts|reflexivity| |exact Post].
    eapply control_frame_context with (c:=withFacts c (postF (boundsFacts c) s)); [repeat split; reflexivity|apply framed_control_frame,State].
  - destruct Correct as [Error Correct]; subst err; eapply Correct; [exact Code|reflexivity|].
    intros u Post; eapply control_error; [exact Conts|reflexivity|exact Post].
Qed.
Theorem break_control G c path p fuel l d F budget : FramedState G c l d F budget ->
  ControlRefines G c path p fuel l d F budget AguaL.Break.
Proof.
  intros State prog h k K Code Conts; eapply (@jump_branch (breakLabel c) (fun u=>u=d)); [exact Code|reflexivity|].
  intros u Eq; subst u; eapply control_break; [exact Conts|reflexivity|apply framed_control_frame,State|apply spost_refl].
Qed.
Print Assumptions normal_control.
Print Assumptions break_control.
End AguaLControlLeaves.
