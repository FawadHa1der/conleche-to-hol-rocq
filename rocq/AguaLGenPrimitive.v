(** Primitive proofs for the actual optimized generator, with arbitrary
    destination registers and exact register-set frames. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare
  X64CompilerBin X64RegFrame AguaL AguaLCompilerLeaf AguaLOperands
  AguaLCompilerDirect AguaLCompilerShift AguaLCompileExpr AguaLLeafObservation.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare
  X64CompilerBin X64RegFrame AguaLCompilerLeaf AguaLOperands
  AguaLCompilerDirect AguaLCompilerShift AguaLCompileExpr AguaLLeafObservation.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenPrimitive.
Definition aluOp op r o := match op with BMul=>Some (IMul r o) | _=>aluDirect op (Reg r) o end.
Definition shiftTo (left : bool) r z := Shift (if left then Shl else Shr) (Reg r) (CImm z).
Theorem aluOp_interp A op r o i d v labels pc (next : data -> effect A) jump Q :
  aluOp op r o=Some i -> operandValue d o=Some v ->
  (forall t,RegValue (oneReg r) d t r (evalBin op (regs d r) v) -> All Q (next t)) ->
  All Q (interp labels pc i d next jump).
Proof.
  intros C O K; destruct op; cbn [aluOp aluDirect] in C; try discriminate;
    inversion C; subst i; cbn [interp].
  - eapply readOp_value; [exact O|]; rewrite readReg64,writeReg64.
    apply K; cbn [evalBin]; rewrite add_comm; apply rv_reg_flags.
  - eapply readOp_value; [exact O|]; rewrite readReg64,writeReg64; apply K,rv_reg_flags.
  - rewrite readReg64; eapply readOp_value; [exact O|]; cbn [undefinedProduct All].
    intros sf zf af pf; apply K,rv_flags_reg.
  - rewrite readReg64; eapply readOp_value; [exact O|]; cbn [All]; intro af; rewrite writeReg64; apply K,rv_reg_flags.
  - rewrite readReg64; eapply readOp_value; [exact O|]; cbn [All]; intro af; rewrite writeReg64; apply K,rv_reg_flags.
  - rewrite readReg64; eapply readOp_value; [exact O|]; cbn [All]; intro af; rewrite writeReg64; apply K,rv_reg_flags.
Qed.
Theorem aluOp_correct op r o i d v : aluOp op r o=Some i -> operandValue d o=Some v ->
  Triple [Instruction i] (fun t=>t=d)
    (fun t=>RegValue (oneReg r) d t r (evalBin op (regs d r) v)).
Proof.
  intros C O p h k t K Code Same N; subst t.
  eapply ev_instruction; [eapply segment_instruction; exact Code|].
  eapply aluOp_interp; [exact C|exact O|]; intros t R; cbn [All].
  replace (Datatypes.S k) with (k+1)%nat by lia; apply N,R.
Qed.
Theorem shiftTo_interp A left r z d labels pc (next : data -> effect A) jump Q :
  (forall t,RegValue (oneReg r) d t r (shifted left (regs d r) z) -> All Q (next t)) ->
  All Q (interp labels pc (shiftTo left r z) d next jump).
Proof.
  intro N; unfold shiftTo; cbn [interp]; rewrite readReg64; cbn [shiftCount].
  destruct (z mod 64 =? 0) eqn:E.
  - rewrite writeReg64; apply N; unfold shifted; apply Z.eqb_eq in E; rewrite E.
    destruct left; rewrite ?Z.shiftl_0_r,?Z.shiftr_0_r,W_U; apply rv_reg.
  - cbn [All]; intro af; destruct (z mod 64 =? 1).
    + rewrite writeReg64; apply N; destruct left; apply rv_reg_flags.
    + cbn [All]; intro ofl; rewrite writeReg64; apply N; destruct left; apply rv_reg_flags.
Qed.
Theorem shiftTo_correct left r z d :
  Triple [Instruction (shiftTo left r z)] (fun t=>t=d)
    (fun t=>RegValue (oneReg r) d t r (shifted left (regs d r) z)).
Proof.
  intros p h k t K Code Same N; subst t; eapply ev_instruction; [eapply segment_instruction; exact Code|].
  apply shiftTo_interp; intros t R; cbn [All].
  replace (Datatypes.S k) with (k+1)%nat by lia; apply N,R.
Qed.
Theorem loadInto_reg_correct ctx e r code d v :
  loadInto (leafContext ctx) r e=Some code -> Ready (leafContext ctx) e d v ->
  Triple code (fun t=>t=d) (fun t=>RegValue (oneReg r) d t r v).
Proof.
  intros C O; eapply triple_weaken with (Q:=fun t=>t=setReg d r v); [intros t E; exact E| |eapply loadInto_ready_correct; eauto].
  intros t E; subst t; apply rv_reg.
Qed.
Theorem lea_reg_correct r a d :
  Triple [Instruction (Lea r a)] (fun t=>t=d) (fun t=>RegValue (oneReg r) d t r (addr d a)).
Proof.
  intros p h k t K C Same N; subst t; eapply ev_lea; [eapply segment_instruction; exact C|].
  replace (Datatypes.S k) with (k+1)%nat by lia; apply N,rv_reg.
Qed.
Print Assumptions aluOp_correct.
Print Assumptions shiftTo_correct.
End AguaLGenPrimitive.
