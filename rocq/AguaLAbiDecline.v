(** Actual setup rejection returns zero/status1 and preserves memory and
    caller-saved obligations. Both buffer-length and region guards are covered. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame X64ReturnHoare X64BranchReturn
  AguaLAbiStub AguaLAbiHead AguaLAbiHeadDecline AguaLAbiTail.
Import ListNotations X64Words X64 X64Hoare X64RegFrame X64ReturnHoare X64BranchReturn
  AguaLAbiStub AguaLAbiHead AguaLAbiHeadDecline AguaLAbiTail.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLAbiDecline.
Record SetupDeclined original ready : Prop := {
  declined_value : regs ready RAX=W 0;
  declined_status : regs ready RDX=W 1;
  declined_stack : regs ready RSP=add (regs original RSP) (W 8);
  declined_regs : forall r,r<>RAX -> r<>RDX -> r<>RSP -> regs ready r=regs original r;
  declined_memory : dmem ready=dmem original;
  declined_zmms : zmms ready=zmms original
}.
Lemma setup_decline_frame original guarded : RegFrame (oneReg RAX) original guarded ->
  SetupDeclined original (setupDeclineState guarded).
Proof.
  intro Guard; constructor; try reflexivity.
  - cbn [setupDeclineState regs setReg]; rewrite (rf_regs Guard RSP) by discriminate; reflexivity.
  - intros r A D S; cbn [setupDeclineState regs setReg]; rewrite !putReg_other by assumption; apply (rf_regs Guard),A.
  - exact (rf_memory Guard).
  - exact (rf_zmms Guard).
Qed.
Theorem setup_decline_return t original target : ~SetupFits t original ->
  load 8 (dmem original) (regs original RSP)=Some (U target) ->
  ReturnTriple (abiStub t) target (fun d=>d=original) (SetupDeclined original).
Proof.
  intros Bad Return.
  replace (abiStub t) with (abiHead t++(AguaLAbiStores.AguaLAbiStores.storesCode 0 (AguaLAbiStores.AguaLAbiStores.abiVals t)++setupEnterCode)++setupDeclineCode)
    by (unfold abiStub; rewrite abi_tail_parts,!app_assoc; reflexivity).
  eapply branch_return; [apply head_decline_correct,Bad|].
  intros program h k guarded K Code Guard Next.
  eapply setup_decline_correct; [rewrite (rf_memory Guard),(rf_regs Guard RSP) by discriminate; exact Return|exact Code|reflexivity|].
  intros ready ->; apply Next,setup_decline_frame,Guard.
Qed.
Print Assumptions setup_decline_return.
End AguaLAbiDecline.
