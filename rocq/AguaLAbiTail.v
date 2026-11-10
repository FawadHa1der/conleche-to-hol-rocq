(** Actual setup-stub entry jump and resource-decline RET. Both paths run
    ordinary machine instructions and preserve the explicit caller state. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64BranchHoare X64JumpHoare X64ReturnHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLAbiLayout AguaLAbiStub AguaLAbiStorePrefix.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64BranchHoare X64JumpHoare X64ReturnHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLAbiLayout AguaLAbiStub AguaLAbiStorePrefix.
Open Scope string_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLAbiTail.
Definition setupEnterPrefix := [movRR RDI R8;movRI RSI (W (Z.of_nat abiFuelM))].
Definition setupEnterCode := setupEnterPrefix++[Instruction (Jump "ca_enter")].
Definition setupEnterState d := setReg (setReg d RDI (regs d R8)) RSI (W (Z.of_nat abiFuelM)).
Definition setupDeclineCode := [Label abiDeclineLabel;movRI RAX (W 0);movRI RDX (W 1);Instruction Ret].
Definition setupDeclineState d := setReg (setReg (setReg d RAX (W 0)) RDX (W 1)) RSP (add (regs d RSP) (W 8)).
Lemma abi_tail_parts : abiTail=setupEnterCode++setupDeclineCode.
Proof. reflexivity. Qed.
Lemma setup_enter_prefix_correct d : Triple setupEnterPrefix (fun u=>u=d) (fun u=>u=setupEnterState d).
Proof.
  change (Triple ([movRR RDI R8]++[movRI RSI (W (Z.of_nat abiFuelM))]) (fun u=>u=d) (fun u=>u=setupEnterState d)).
  eapply triple_bind with (Q:=fun u=>u=setReg d RDI (regs d R8)).
  - eapply triple_weaken; [|intros u E; exact E|apply triple_movRR]. intros u ->; reflexivity.
  - intros u ->; apply immediate_exact.
Qed.
Theorem setup_enter_correct d : BranchTriple setupEnterCode "ca_enter" true (fun u=>u=d) (fun u=>u=setupEnterState d).
Proof. unfold setupEnterCode; eapply triple_branch; [apply setup_enter_prefix_correct|apply jump_branch]. Qed.
Theorem setup_decline_correct d target : load 8 (dmem d) (regs d RSP)=Some (U target) ->
  ReturnTriple setupDeclineCode target (fun u=>u=d) (fun u=>u=setupDeclineState d).
Proof.
  intro Return; change (ReturnTriple ([Label abiDeclineLabel]++[movRI RAX (W 0);movRI RDX (W 1);Instruction Ret]) target
    (fun u=>u=d) (fun u=>u=setupDeclineState d)).
  eapply return_prefix_bind; [apply label_triple|]. intros u ->.
  change (ReturnTriple ([movRI RAX (W 0)]++[movRI RDX (W 1);Instruction Ret]) target (fun u=>u=d) (fun u=>u=setupDeclineState d)).
  eapply return_prefix_bind; [apply immediate_exact|]; intros u ->.
  change (ReturnTriple ([movRI RDX (W 1)]++[Instruction Ret]) target (fun u=>u=setReg d RAX (W 0)) (fun u=>u=setupDeclineState d)).
  eapply return_prefix_bind; [apply immediate_exact|]; intros u ->.
  intros prog h k u K Code Same Next; subst u; eapply ev_ret; [eapply segment_instruction; exact Code|exact Return|].
  rewrite W_U; apply Next; reflexivity.
Qed.
Theorem setup_enter_fields d : regs (setupEnterState d) RDI=regs d R8 /\
  regs (setupEnterState d) RSI=W (Z.of_nat abiFuelM) /\ dmem (setupEnterState d)=dmem d /\
  zmms (setupEnterState d)=zmms d /\
  (forall r,r<>RDI -> r<>RSI -> regs (setupEnterState d) r=regs d r).
Proof. repeat split; try reflexivity; intros r D I; cbn [setupEnterState regs setReg]; now rewrite !putReg_other. Qed.
Print Assumptions setup_decline_correct.
End AguaLAbiTail.
