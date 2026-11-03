(** Actual stack-limit load, unsigned distance comparison, and exhaustion
    branch. Both the successful and failing machine paths are proved. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Hoare X64CompilerBin X64RegFrame X64ExitHoare
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLGenPrimitive AguaLLoadResultStep
  AguaLGenReadPrimitive AguaLGenGuardErrors AguaLCompileFunction.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Hoare X64CompilerBin X64RegFrame X64ExitHoare
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLGenPrimitive AguaLLoadResultStep
  AguaLGenReadPrimitive AguaLGenGuardErrors AguaLCompileFunction.
Set Implicit Arguments.
Module AguaLStackCheck.
Definition stackDistance := [movRR RAX RSP;Instruction (Bin Sub (Reg RAX) (RM (Mem (slot R15 8))))].
Theorem stackDistance_correct d limit : load 8 (dmem d) (addr d (slot R15 8))=Some (U limit) ->
  Triple stackDistance (fun t=>t=d) (fun t=>RegValue (oneReg RAX) d t RAX (sub (regs d RSP) limit)).
Proof.
  intro Limit; change (Triple ([movRR RAX RSP]++[Instruction (Bin Sub (Reg RAX) (RM (Mem (slot R15 8))))])
    (fun t=>t=d) (fun t=>RegValue (oneReg RAX) d t RAX (sub (regs d RSP) limit))).
  eapply triple_bind; [eapply move_operand_reg with (v:=regs d RSP); reflexivity|].
  intros mid Move; eapply triple_weaken; [intros t E; exact E| |apply (@aluOp_correct BSub RAX (RM (Mem (slot R15 8))) _ mid limit); [reflexivity|]].
  - intros t Sub; constructor.
    + eapply frame_continue; [exact (rv_frame Move)|exact (rv_frame Sub)|auto].
    + rewrite (rv_value Sub),(rv_value Move); reflexivity.
  - cbn [operandValue]; rewrite (rf_memory (rv_frame Move)).
    assert (Addr: addr mid (slot R15 8)=addr d (slot R15 8)).
    { eapply addr_regFrame; [exact (rv_frame Move)|split; [unfold oneReg; discriminate|exact I]]. }
    rewrite Addr,Limit; cbn [option_map]; rewrite W_U; reflexivity.
Qed.
Theorem stackCheck_pass c F d limit : load 8 (dmem d) (addr d (slot R15 8))=Some (U limit) ->
  (U (W (stackThreshold c F))<=U (sub (regs d RSP) limit))%Z ->
  Triple (stackCheck c F) (fun t=>t=d) (fun t=>RegValue (oneReg RAX) d t RAX (sub (regs d RSP) limit)).
Proof.
  intros Limit Enough; change (Triple (stackDistance++[Instruction (Cmp (Reg RAX) (Imm (stackThreshold c F)));Instruction (JumpIf CB "ca_exhausted")])
    (fun t=>t=d) (fun t=>RegValue (oneReg RAX) d t RAX (sub (regs d RSP) limit))).
  eapply triple_bind; [apply stackDistance_correct; exact Limit|].
  intros mid Distance; eapply triple_weaken; [intros t E; exact E| |eapply guard_false_correct with
    (va:=regs mid RAX) (vb:=W (stackThreshold c F)); [reflexivity|reflexivity|]].
  - intros t Guard; constructor.
    + eapply frame_continue; [exact (rv_frame Distance)|exact Guard|unfold noRegs; contradiction].
    + rewrite (rf_regs Guard RAX ltac:(unfold noRegs; tauto)); exact (rv_value Distance).
  - rewrite cmp_unsigned_below,(rv_value Distance); apply Z.ltb_ge; exact Enough.
Qed.
Theorem stackCheck_exhausted c F d limit : load 8 (dmem d) (addr d (slot R15 8))=Some (U limit) ->
  (U (sub (regs d RSP) limit)<U (W (stackThreshold c F)))%Z ->
  Exits (stackCheck c F) "ca_exhausted"%string (fun t=>t=d).
Proof.
  intros Limit Lacking; change (Exits (stackDistance++[Instruction (Cmp (Reg RAX) (Imm (stackThreshold c F)));Instruction (JumpIf CB "ca_exhausted")])
    "ca_exhausted"%string (fun t=>t=d)).
  eapply exits_prefix; [apply stackDistance_correct; exact Limit|].
  intros mid Distance; eapply guard_true_exits with (va:=regs mid RAX) (vb:=W (stackThreshold c F));
    [reflexivity|reflexivity|]. rewrite cmp_unsigned_below,(rv_value Distance); apply Z.ltb_lt; exact Lacking.
Qed.
Print Assumptions stackCheck_pass.
Print Assumptions stackCheck_exhausted.
End AguaLStackCheck.
