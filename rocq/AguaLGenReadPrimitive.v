(** Actual register-parameterized bounds checks and reads used by genLd,
    genLdT, genLd32 and genLd32h. Memory premises are concrete byte loads. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64RegFrame
  AguaL AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLCompilerCmp AguaLCompilerCompare
  AguaLCompilerRead AguaLGen AguaLGenObserve AguaLGenContract.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64RegFrame
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLCompilerCmp AguaLCompilerCompare
  AguaLCompilerRead AguaLGen AguaLGenObserve AguaLGenContract.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenReadPrimitive.
Definition noRegs (_ : reg) : Prop := False.
Definition readAny kind dst a := match kind with
  | Read8=>Instruction (MovZX8 dst a) | Read64=>movRM dst a
  | _=>Instruction (Mov32 (Reg dst) (Mem a)) end.
Lemma addressFree_none a : AddressFree noRegs a.
Proof. split; [unfold noRegs; tauto|destruct (index a) as [[r sc]|]; unfold noRegs; tauto]. Qed.
Lemma addr_noRegs d t a : RegFrame noRegs d t -> addr t a=addr d a.
Proof. intro F; eapply addr_regFrame; [exact F|apply addressFree_none]. Qed.
Theorem readAny_correct kind dst a d value : load (readWidth kind) (dmem d) (addr d a)=Some (U value) ->
  Triple [readAny kind dst a] (fun t=>t=d) (fun t=>RegValue (oneReg dst) d t dst value).
Proof.
  intros L p h k t K C Same N; subst t; destruct kind.
  - eapply ev_movZX8; [eapply segment_instruction; exact C|exact L|].
    rewrite W_U; replace (Datatypes.S k) with (k+1)%nat by lia; apply N,rv_reg.
  - eapply ev_movRM; [eapply segment_instruction; exact C|exact L|].
    rewrite W_U; replace (Datatypes.S k) with (k+1)%nat by lia; apply N,rv_reg.
  - eapply ev_mov32RM; [eapply segment_instruction; exact C|exact L|].
    rewrite W_U; replace (Datatypes.S k) with (k+1)%nat by lia; apply N,rv_reg.
  - eapply ev_mov32RM; [eapply segment_instruction; exact C|exact L|].
    rewrite W_U; replace (Datatypes.S k) with (k+1)%nat by lia; apply N,rv_reg.

Qed.
Theorem readFromBase_correct kind baseReg dst bs target d bp value :
  load 8 (dmem d) (addr d bs)=Some (U bp) ->
  load (readWidth kind) (dmem d) (addr (setReg d baseReg bp) target)=Some (U value) ->
  Triple [movRM baseReg bs;readAny kind dst target] (fun t=>t=d)
    (fun t=>RegValue (allowed dst [baseReg]) d t dst value).
Proof.
  intros Base Data p h k t K C Same N; subst t; eapply ev_movRM;
    [eapply segment_instruction; exact C|exact Base|]; rewrite W_U.
  eapply (@readAny_correct kind dst target (setReg d baseReg bp) value); [exact Data|exact (segment_tail C)|reflexivity|].
  intros out V; cbn [List.length].
  replace (Datatypes.S k+1)%nat with (k+2)%nat by lia; apply N; constructor.
  - eapply rf_weaken; [|eapply rf_trans; [apply rf_reg|exact (rv_frame V)]].
    unfold regUnion,oneReg,allowed; intros r [E|E]; subst r; cbn [In]; auto.
  - exact (rv_value V).
Qed.
Theorem guard_false_correct cc m o target d va vb :
  operandValue d (RM m)=Some va -> operandValue d o=Some vb ->
  test cc (subFlags va vb (sub va vb))=false ->
  Triple [Instruction (Cmp m o);jcc cc target] (fun t=>t=d)
    (fun t=>RegFrame noRegs d t).
Proof.
  intros A B Test p h k t K C Same N; subst t.
  eapply cmp_operand_correct; [exact A|exact B|eapply segment_app_left; exact C|reflexivity|].
  intros compared E; subst compared; cbn [List.length].
  replace (k+1)%nat with (Datatypes.S k) by lia.
  eapply ev_branch; [eapply segment_instruction; exact (segment_tail C)|].
  cbn [machine status setFlags]; rewrite Test.
  replace (Datatypes.S (Datatypes.S k)) with (k+2)%nat by lia; apply N,rf_flags.
Qed.
Theorem checkReg_correct ck r ln d n :
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U (regs d r)<n ->
  Triple (checkReg ck r ln) (fun t=>t=d) (fun t=>RegFrame noRegs d t).
Proof.
  intros Len Fit Bound; destruct ck; [|intros p h k t K C Same N; subst t;
    change (Eventually (hostExecutable h) K (State d (addrOf h k))); rewrite <-(Nat.add_0_r k); apply N,rf_refl].
  unfold checkReg,chkR; eapply guard_false_correct with (va:=regs d r) (vb:=W n).
  - reflexivity.
  - cbn [operandValue]; rewrite Len; reflexivity.
  - rewrite cmp_unsigned_above_equal,U_W,Z.mod_small by exact Fit.
    apply negb_false_iff,Z.ltb_lt,Bound.
Qed.
Theorem checkImm_correct ck r n d :
  Z.of_nat n<wordModulus -> U (regs d r)<Z.of_nat n ->
  Triple (checkImm ck r n) (fun t=>t=d) (fun t=>RegFrame noRegs d t).
Proof.
  intros Fit Bound; destruct ck; [|intros p h k t K C Same N; subst t;
    change (Eventually (hostExecutable h) K (State d (addrOf h k))); rewrite <-(Nat.add_0_r k); apply N,rf_refl].
  unfold checkImm; eapply guard_false_correct with (va:=regs d r) (vb:=W (Z.of_nat n)); [reflexivity|reflexivity|].
  rewrite cmp_unsigned_above_equal,U_W,Z.mod_small by lia; apply negb_false_iff,Z.ltb_lt,Bound.
Qed.
Theorem constant_check_correct ln k d n :
  load 8 (dmem d) (addr d ln)=Some n -> 0<=k<n -> n<wordModulus ->
  Triple [Instruction (Cmp (Mem ln) (Imm k));jcc CBE "ca_error"%string]
    (fun t=>t=d) (fun t=>RegFrame noRegs d t).
Proof.
  intros Len Bound Fit; eapply guard_false_correct with (va:=W n) (vb:=W k).
  - cbn [operandValue]; rewrite Len; reflexivity.
  - reflexivity.
  - change (test (cmpCC AguaL.Ule) (subFlags (W n) (W k) (sub (W n) (W k)))=false).
    rewrite cmpCC_correct; cbn [AguaL.evalCmp]; rewrite !U_W,!Z.mod_small by lia; apply Z.leb_gt; lia.
Qed.
Print Assumptions readFromBase_correct.
Print Assumptions constant_check_correct.
End AguaLGenReadPrimitive.
