(** All three actual setup rejection guards. Unsigned resource size and
    signed buffer lengths are distinguished exactly as in Compiler/Abi.lean. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Hoare X64BranchHoare X64JumpHoare X64RegFrame
  AguaLCompilerLeaf AguaLCompileExpr AguaLCompilerCmp AguaLGenContract AguaLAbiStub AguaLAbiGuard AguaLAbiHead AguaLAbiStorePrefix.
Import ListNotations X64Words X64 X64Proofs X64Hoare X64BranchHoare X64JumpHoare X64RegFrame
  AguaLCompilerLeaf AguaLCompileExpr AguaLCompilerCmp AguaLGenContract AguaLAbiStub AguaLAbiGuard AguaLAbiHead AguaLAbiStorePrefix.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLAbiHeadDecline.
Theorem head_size_decline need d : U (regs d R9)<U need ->
  BranchTriple (headCodeW need) abiDeclineLabel true (fun u=>u=d) (fun u=>u=headSizedW need d).
Proof.
  intro Small; unfold headCodeW; eapply triple_branch_bind; [apply label_triple|]; intros u ->.
  eapply triple_branch_bind; [apply immediate_exact|]; intros u ->.
  apply branch_taken_suffix; eapply setup_guard_correct; [reflexivity|reflexivity|].
  rewrite cmp_unsigned_below; apply Z.ltb_lt,Small.
Qed.
Theorem head_input_decline need d : U need<=U (regs d R9) -> S (regs d RSI)<0 ->
  BranchTriple (headCodeW need) abiDeclineLabel true (fun u=>u=d) (fun u=>u=headInputW need d).
Proof.
  intros Fits Large; unfold headCodeW; eapply triple_branch_bind; [apply label_triple|]; intros u ->.
  eapply triple_branch_bind; [apply immediate_exact|]; intros u ->.
  eapply triple_branch_bind; [apply head_size_pass,Fits|]; intros u ->.
  apply branch_taken_suffix; eapply setup_guard_correct; [reflexivity|reflexivity|].
  rewrite cmp_signed_less; change ((S (regs d RSI)<?0)=true); apply Z.ltb_lt,Large.
Qed.
Theorem head_pins_decline need d : U need<=U (regs d R9) -> 0<=S (regs d RSI) -> S (regs d RCX)<0 ->
  BranchTriple (headCodeW need) abiDeclineLabel true (fun u=>u=d) (fun u=>u=headStateW need d).
Proof.
  intros Fits Input Large; unfold headCodeW; eapply triple_branch_bind; [apply label_triple|]; intros u ->.
  eapply triple_branch_bind; [apply immediate_exact|]; intros u ->.
  eapply triple_branch_bind; [apply head_size_pass,Fits|]; intros u ->.
  eapply triple_branch_bind; [apply head_input_pass,Input|]; intros u ->.
  eapply setup_guard_correct; [reflexivity|reflexivity|].
  rewrite cmp_signed_less; change ((S (regs d RCX)<?0)=true); apply Z.ltb_lt,Large.
Qed.
Lemma head_sized_frame need d : RegFrame (oneReg RAX) d (headSizedW need d).
Proof. constructor; try reflexivity; intros r R; cbn [headSizedW headLoadedW regs setFlags setReg]; apply putReg_other,R. Qed.
Lemma head_input_frame need d : RegFrame (oneReg RAX) d (headInputW need d).
Proof. constructor; try reflexivity; intros r R; cbn [headInputW headSizedW headLoadedW regs setFlags setReg]; apply putReg_other,R. Qed.
Lemma head_state_frame need d : RegFrame (oneReg RAX) d (headStateW need d).
Proof. constructor; try reflexivity; intros r R; cbn [headStateW headInputW headSizedW headLoadedW regs setFlags setReg]; apply putReg_other,R. Qed.
Theorem head_decline_correct need d : ~HeadFitsW need d ->
  BranchTriple (headCodeW need) abiDeclineLabel true (fun u=>u=d) (RegFrame (oneReg RAX) d).
Proof.
  intro Bad; destruct (Z_le_gt_dec (U need) (U (regs d R9))) as [Fits|Small].
  - destruct (Z_le_gt_dec 0 (S (regs d RSI))) as [Input|Large].
    + destruct (Z_le_gt_dec 0 (S (regs d RCX))) as [Pins|Large].
      * exfalso; apply Bad; repeat split; assumption.
      * eapply branch_weaken with (Q:=fun u=>u=headStateW need d); [intros u H; exact H|intros u ->; apply head_state_frame|exact (head_pins_decline need d Fits Input ltac:(lia))].
    + eapply branch_weaken with (Q:=fun u=>u=headInputW need d); [intros u H; exact H|intros u ->; apply head_input_frame|exact (head_input_decline need d Fits ltac:(lia))].
  - eapply branch_weaken with (Q:=fun u=>u=headSizedW need d); [intros u H; exact H|intros u ->; apply head_sized_frame|exact (head_size_decline need d ltac:(lia))].
Qed.
Print Assumptions head_decline_correct.
End AguaLAbiHeadDecline.
