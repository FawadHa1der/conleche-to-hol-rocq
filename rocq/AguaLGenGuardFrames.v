(** Failure edges of all optimized load guards, with their actual operand
    order, signed immediate interpretation, and unsigned branch condition. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Hoare X64RegFrame
  X64BranchHoare X64RegisterExit AguaL AguaLOperands AguaLCompilerCompare AguaLCompilerCmp
  AguaLCompileExpr AguaLGen AguaLGenCompare AguaLGenReadPrimitive.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Hoare X64RegFrame X64BranchHoare X64RegisterExit
  AguaLOperands AguaLCompilerCompare AguaLCompilerCmp AguaLCompileExpr AguaLGen AguaLGenCompare AguaLGenReadPrimitive.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenGuardFrames.
Theorem guard_true_exits A a b cc label d va vb :
  operandValue d (RM a)=Some va -> operandValue d b=Some vb ->
  test cc (subFlags va vb (sub va vb))=true ->
  RegExits [Instruction (Cmp a b);jcc cc label] label A d.
Proof.
  intros OA B Take; change (BranchTriple ([Instruction (Cmp a b)]++[Instruction (JumpIf cc label)]) label true (fun t=>t=d) (fun t=>RegFrame A d t)).
  eapply prefix_flags_branch; eapply triple_weaken with (Q:=fun t=>t=setFlags d (subFlags va vb (sub va vb)));
    [intros t E; exact E| |eapply cmp_operand_correct; [exact OA|exact B]].
  intros t E; subst t; split; [apply rf_flags|exact Take].
Qed.
Theorem checkReg_exits A r ln d n : load 8 (dmem d) (addr d ln)=Some n ->
  0<=n<wordModulus -> n<=U (regs d r) ->
  RegExits (checkReg true r ln) "ca_error"%string A d.
Proof.
  intros Len Fit Bound; unfold checkReg,chkR; eapply guard_true_exits with (va:=regs d r) (vb:=W n).
  - reflexivity.
  - cbn [operandValue]; rewrite Len; reflexivity.
  - rewrite cmp_unsigned_above_equal,U_W,Z.mod_small by exact Fit.
    apply negb_true_iff,Z.ltb_ge,Bound.
Qed.
Theorem checkImm_exits A r n d : Z.of_nat n<wordModulus -> Z.of_nat n<=U (regs d r) ->
  RegExits (checkImm true r n) "ca_error"%string A d.
Proof.
  intros Fit Bound; unfold checkImm; eapply guard_true_exits with (va:=regs d r) (vb:=W (Z.of_nat n)); [reflexivity|reflexivity|].
  rewrite cmp_unsigned_above_equal,U_W,Z.mod_small by lia; apply negb_true_iff,Z.ltb_ge,Bound.
Qed.
Theorem constant_check_exits A ln k d n : load 8 (dmem d) (addr d ln)=Some n ->
  0<=n<wordModulus -> 0<=k<wordModulus -> n<=k ->
  RegExits [Instruction (Cmp (Mem ln) (Imm k));jcc CBE "ca_error"%string] "ca_error"%string A d.
Proof.
  intros Len N K Bound; eapply guard_true_exits with (va:=W n) (vb:=W k).
  - cbn [operandValue]; rewrite Len; reflexivity.
  - reflexivity.
  - change (test (cmpCC AguaL.Ule) (subFlags (W n) (W k) (sub (W n) (W k)))=true).
    rewrite cmpCC_correct; cbn [AguaL.evalCmp]; rewrite !U_W,!Z.mod_small by lia; apply Z.leb_le; lia.
Qed.
Print Assumptions constant_check_exits.
End AguaLGenGuardFrames.
