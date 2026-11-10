(** The MOV/ADD prefixes used by actual ABI table stores. The theorem is
    over the existing instruction semantics and preserves every non-RAX
    register and all memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64CompilerBin X64RegFrame
  AguaLCompilerLeaf AguaLCompileExpr AguaLOperands AguaLGenPrimitive AguaLGenContract AguaLAbiStores.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64CompilerBin X64RegFrame
  AguaLCompilerLeaf AguaLCompileExpr AguaLOperands AguaLGenPrimitive AguaLGenContract AguaLAbiStores.
Set Implicit Arguments.
Module AguaLAbiStorePrefix.
Definition valueRegister v := match v with SetupReg r=>r|_=>RAX end.
Definition valueCode v := match v with
| SetupReg _=>[]|SetupImm w=>[movRI RAX w]
| SetupAddr off=>[movRI RAX (W (Z.of_nat off));Instruction (Bin Add (Reg RAX) (RM (Reg R8)))] end.
Theorem setup_code_split off v : setupCode off v=valueCode v++[movMR (slot R8 (Z.of_nat off)) (valueRegister v)].
Proof. destruct v; reflexivity. Qed.
Lemma immediate_exact r w d : Triple [movRI r w] (fun t=>t=d) (fun t=>t=setReg d r w).
Proof.
  intros prog h k t K Code Same Next; subst t; unfold movRI in Code.
  eapply ev_movRI; [eapply segment_instruction; exact Code|].
  rewrite word_signed_roundtrip; replace (Datatypes.S k) with (k+1)%nat by lia; apply Next; reflexivity.
Qed.
Theorem setup_value_correct v d : Triple (valueCode v) (fun t=>t=d)
  (fun t=>RegValue (oneReg RAX) d t (valueRegister v) (setupValueOf (regs d) v)).
Proof.
  destruct v as [r|w|off]; cbn [valueCode valueRegister setupValueOf].
  - eapply triple_weaken with (Q:=fun t=>t=d); [intros t E; exact E| |apply triple_nil].
    intros t ->; constructor; [apply rf_refl|reflexivity].
  - eapply triple_weaken; [intros t E; exact E| |apply immediate_exact].
    intros t ->; apply rv_reg.
  - change (Triple ([movRI RAX (W (Z.of_nat off))]++[Instruction (Bin Add (Reg RAX) (RM (Reg R8)))])
      (fun t=>t=d) (fun t=>RegValue (oneReg RAX) d t RAX (W (U (regs d R8)+Z.of_nat off)))).
    eapply triple_bind; [apply immediate_exact|]; intros loaded ->.
    eapply triple_weaken with (Q:=fun t=>RegValue (oneReg RAX) (setReg d RAX (W (Z.of_nat off))) t RAX
      (evalBin BAdd (regs (setReg d RAX (W (Z.of_nat off))) RAX) (regs d R8))).
    + intros t E; exact E.
    + intros t Value; constructor.
      * eapply rf_weaken; [|eapply rf_trans; [apply rf_reg|exact (rv_frame Value)]].
        intros q [Q|Q]; exact Q.
      * rewrite (rv_value Value); cbn [evalBin regs setReg]; rewrite putReg_same.
        unfold add; rewrite U_W,W_add_mod; rewrite Z.add_comm; reflexivity.
    + eapply aluOp_correct; [reflexivity|].
      cbn [operandValue regs setReg]; rewrite putReg_other by discriminate; reflexivity.
Qed.
Print Assumptions setup_value_correct.
End AguaLAbiStorePrefix.
