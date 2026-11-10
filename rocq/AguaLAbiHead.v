(** Successful execution of all three real ca_setup resource guards. The
    incoming resource lengths retain their unsigned/signed ABI meaning. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64BranchHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLCompilerCmp AguaLGenContract AguaLAbiLayout AguaLAbiStub AguaLAbiStorePrefix AguaLAbiGuard.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64BranchHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLCompilerCmp AguaLGenContract AguaLAbiLayout AguaLAbiStub AguaLAbiStorePrefix AguaLAbiGuard.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLAbiHead.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Definition headLoadedW need d := setReg d RAX need.
Definition headSizedW need d := setFlags (headLoadedW need d)
  (subFlags (regs d R9) need (sub (regs d R9) need)).
Definition headInputW need d := setFlags (headSizedW need d)
  (subFlags (regs d RSI) (W 0) (sub (regs d RSI) (W 0))).
Definition headStateW need d := setFlags (headInputW need d)
  (subFlags (regs d RCX) (W 0) (sub (regs d RCX) (W 0))).
Definition HeadFitsW need d := U need<=U (regs d R9) /\
  0<=S (regs d RSI) /\ 0<=S (regs d RCX).
Definition headCodeW need := [Label abiSetupLabel]++[movRI RAX need]++
  setupGuard (Reg R9) (RM (Reg RAX)) CB abiDeclineLabel++
  setupGuard (Reg RSI) (Imm 0) CL abiDeclineLabel++
  setupGuard (Reg RCX) (Imm 0) CL abiDeclineLabel.
Lemma head_size_pass need d : U need<=U (regs d R9) ->
  Triple (setupGuard (Reg R9) (RM (Reg RAX)) CB abiDeclineLabel)
    (fun u=>u=headLoadedW need d) (fun u=>u=headSizedW need d).
Proof.
  intro Fit; eapply (@setup_guard_pass (Reg R9) (RM (Reg RAX)) CB abiDeclineLabel
    (headLoadedW need d) (regs d R9) need); [reflexivity|reflexivity|].
  rewrite cmp_unsigned_below; apply Z.ltb_ge; exact Fit.
Qed.
Lemma head_input_pass need d : 0<=S (regs d RSI) ->
  Triple (setupGuard (Reg RSI) (Imm 0) CL abiDeclineLabel)
    (fun u=>u=headSizedW need d) (fun u=>u=headInputW need d).
Proof.
  intro Fit; eapply setup_guard_pass; [reflexivity|reflexivity|].
  rewrite cmp_signed_less; change ((S (regs d RSI)<?0)=false); apply Z.ltb_ge; exact Fit.
Qed.
Lemma head_pins_pass need d : 0<=S (regs d RCX) ->
  Triple (setupGuard (Reg RCX) (Imm 0) CL abiDeclineLabel)
    (fun u=>u=headInputW need d) (fun u=>u=headStateW need d).
Proof.
  intro Fit; eapply setup_guard_pass; [reflexivity|reflexivity|].
  rewrite cmp_signed_less; change ((S (regs d RCX)<?0)=false); apply Z.ltb_ge; exact Fit.
Qed.
Theorem head_correct need d : HeadFitsW need d ->
  Triple (headCodeW need) (fun u=>u=d) (fun u=>u=headStateW need d).
Proof.
  intros [Region [Input Pins]]; unfold headCodeW.
  eapply triple_app; [apply label_triple|].
  eapply triple_app; [apply immediate_exact|].
  eapply triple_app; [apply head_size_pass,Region|].
  eapply triple_app; [apply head_input_pass,Input|apply head_pins_pass,Pins].
Qed.
Theorem head_fields need d : dmem (headStateW need d)=dmem d /\
  zmms (headStateW need d)=zmms d /\ regs (headStateW need d) RAX=need /\
  (forall r,r<>RAX -> regs (headStateW need d) r=regs d r).
Proof.
  repeat split; try reflexivity; intros r H; cbn [headStateW headInputW headSizedW headLoadedW regs setFlags setReg].
  now rewrite putReg_other.
Qed.
Definition headState t d := headStateW (W (Z.of_nat (abiNeed t))) d.
Definition SetupFits t d := HeadFitsW (W (Z.of_nat (abiNeed t))) d.
Theorem abi_head_correct t d : SetupFits t d ->
  Triple (abiHead t) (fun u=>u=d) (fun u=>u=headState t d).
Proof. exact (@head_correct (W (Z.of_nat (abiNeed t))) d). Qed.
Theorem abi_head_fields t d : dmem (headState t d)=dmem d /\
  zmms (headState t d)=zmms d /\ regs (headState t d) RAX=W (Z.of_nat (abiNeed t)) /\
  (forall r,r<>RAX -> regs (headState t d) r=regs d r).
Proof. exact (head_fields (W (Z.of_nat (abiNeed t))) d). Qed.
Print Assumptions abi_head_correct.
End AguaLAbiHead.
