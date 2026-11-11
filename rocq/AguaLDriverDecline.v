(** Real driver allocation rejection: MOV RAX,0; MOV RDX,1; RET.
    The original caller destination and all six saved registers survive. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64ReturnHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLAbiStorePrefix
  AguaLPhysicalLayout AguaLProtectedFinish AguaLCompilerOutcome AguaLTrampolineExit AguaLAbiCall AguaLDriverGuard.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64ReturnHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLAbiStorePrefix
  AguaLPhysicalLayout AguaLProtectedFinish AguaLCompilerOutcome AguaLTrampolineExit AguaLAbiCall AguaLDriverGuard.
Unset Implicit Arguments.
Module AguaLDriverDecline.
Definition driverDeclineCode := [movRI RAX (W 0);movRI RDX (W 1);Instruction Ret].
Definition driverDeclined d := setReg (setReg (setReg d RAX (W 0)) RDX (W 1)) RSP (add (regs d RSP) (W 8)).
Theorem driver_decline_correct d target : load 8 (dmem d) (regs d RSP)=Some (U target) ->
  ReturnTriple driverDeclineCode target (fun u=>u=d) (fun u=>u=driverDeclined d).
Proof.
  intro Return; unfold driverDeclineCode; change (ReturnTriple ([movRI RAX (W 0)]++
    [movRI RDX (W 1);Instruction Ret]) target (fun u=>u=d) (fun u=>u=driverDeclined d)).
  eapply return_prefix_bind; [apply immediate_exact|]; intros u ->.
  change (ReturnTriple ([movRI RDX (W 1)]++[Instruction Ret]) target
    (fun u=>u=setReg d RAX (W 0)) (fun u=>u=driverDeclined d)).
  eapply return_prefix_bind; [apply immediate_exact|]; intros u ->.
  intros p h k u K Code Same Next; subst u; eapply ev_ret; [eapply segment_instruction; exact Code|exact Return|].
  rewrite W_U; apply Next; reflexivity.
Qed.
Theorem driver_declined_return G sp original need r : regs original RSP=address sp ->
  Returned G sp original r (driverDeclined (driverGuardState need original)).
Proof.
  intro Stack; constructor; try reflexivity.
  - change (add (regs original RSP) (W 8)=address (sp+8)); rewrite Stack,add_address_eight; reflexivity.
  - left; reflexivity.
Qed.
Theorem driver_decline_run program (h:Host program) site G need base size ip pp sp input pins target original r :
  AbiCall base size ip pp sp input pins target original -> Segment program site driverDeclineCode ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target r)
    (State (driverGuardState need original) (addrOf h site)).
Proof.
  intros Call Code; eapply driver_decline_correct.
  - rewrite driver_guard_memory,driver_guard_register by discriminate; rewrite (call_stack Call); exact (call_return Call).
  - exact Code.
  - reflexivity.
  - intros u ->; apply Ev_done; split; [reflexivity|apply driver_declined_return,(call_stack Call)].
Qed.
Print Assumptions driver_decline_run.
End AguaLDriverDecline.
