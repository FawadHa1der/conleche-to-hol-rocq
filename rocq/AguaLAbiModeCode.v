(** The two real stage-A entry prefixes differ only in the mode literal.
    The size guard is an unsigned CMP/JB and the mode update is MOV/store. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Memory X64Hoare X64BranchHoare X64JumpHoare
  X64Frames X64RegFrame X64FullFrame AguaLCompilerLeaf AguaLCompileExpr AguaLCompilerCmp AguaLGenContract
  AguaLAbiStub AguaLAbiStores AguaLAbiStorePrefix AguaLAbiStoreStep AguaLAbiHead AguaLAbiGuard.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Memory X64Hoare X64BranchHoare X64JumpHoare
  X64Frames X64RegFrame X64FullFrame AguaLCompilerLeaf AguaLCompileExpr AguaLCompilerCmp AguaLGenContract
  AguaLAbiStub AguaLAbiStores AguaLAbiStorePrefix AguaLAbiStoreStep AguaLAbiHead AguaLAbiGuard.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLAbiModeCode.
Definition modeHead label need := [Label label]++[movRI RAX need]++
  setupGuard (Reg R9) (RM (Reg RAX)) CB abiSetupLabel.
Definition modeCode label need off value := modeHead label need++
  setupCode off (SetupImm value)++[Instruction (Jump abiSetupLabel)].
Record ModeEntered off value before after : Prop := {
  mode_frame : FullFrame (oneReg RAX) (region (setupAddress before off) 8) before after;
  mode_memory : dmem after=store 8 (dmem before) (setupAddress before off) (U value)
}.
Lemma mode_head_correct label need d : (U need<=U (regs d R9))%Z ->
  Triple (modeHead label need) (fun u=>u=d) (fun u=>u=headSizedW need d).
Proof.
  intro Fit; unfold modeHead; eapply triple_app; [apply label_triple|].
  eapply triple_app; [apply immediate_exact|].
  eapply setup_guard_pass; [reflexivity|reflexivity|].
  rewrite cmp_unsigned_below; apply Z.ltb_ge; exact Fit.
Qed.
Lemma mode_head_frame need d : RegFrame (oneReg RAX) d (headSizedW need d).
Proof.
  constructor; try reflexivity; intros r R.
  cbn [headSizedW headLoadedW regs setFlags setReg]; apply putReg_other,R.
Qed.
Theorem mode_entry_correct label need off value d : (U need<=U (regs d R9))%Z ->
  (exists old,load 8 (dmem d) (setupAddress d off)=Some old) ->
  BranchTriple (modeCode label need off value) abiSetupLabel true (fun u=>u=d) (ModeEntered off value d).
Proof.
  intros Fit Owned; unfold modeCode; eapply triple_branch_bind.
  - apply mode_head_correct,Fit.
  - intros guarded ->; eapply triple_branch_bind.
    + apply setup_store_correct; exact Owned.
    + intros written Stored; eapply branch_weaken; [intros u ->; exact Stored| |apply jump_branch].
      intros u Update; constructor.
      * eapply full_trans_same; [apply full_from_register,mode_head_frame|exact (setup_store_frame Update)].
      * exact (setup_store_memory Update).
Qed.
Print Assumptions mode_entry_correct.
End AguaLAbiModeCode.
