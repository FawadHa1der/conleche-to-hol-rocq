(** Both actual conditional-abort optimizations. The nonzero case derives
    RBX observation safety from the compiler allocation test and keeps the
    preloaded abort value through all condition implementations. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64BranchHoare X64ExitHoare
  AguaL AguaLCompilerLeaf AguaLCompileExpr AguaLGenErrorContract AguaLCondContract AguaLCompileCond
  AguaLCompileContext AguaLCompileStmt AguaLConditionCommand AguaLFreeAbortRegister.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64BranchHoare X64ExitHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenErrorContract AguaLCondContract AguaLCompileCond
  AguaLCompileContext AguaLCompileStmt AguaLConditionCommand AguaLFreeAbortRegister.
Set Implicit Arguments.
Module AguaLConditionalAbort.
Lemma compile_ite_zero c path condition : compileS c path (AguaL.Ite condition (AguaL.Stop (AguaL.Const (W 0))) AguaL.Skip)=
  compileCondition c (child path 3) condition true "ca_error"%string.
Proof. cbn [compileS]; rewrite eqb_refl; reflexivity. Qed.
Lemma compile_ite_abort c path condition k : eqb k (W 0)=false -> rbxFree c=true ->
  compileS c path (AguaL.Ite condition (AguaL.Stop (AguaL.Const k)) AguaL.Skip)=
  [movRI RBX k]++compileCondition c (child path 3) condition true "ca_abort"%string.
Proof. intros Nonzero Free; cbn [compileS]; rewrite Nonzero,Free; reflexivity. Qed.
Theorem compile_ite_zero_correct c w l d path condition value budget :
  AguaL.evalC condition l=AguaL.Ok value -> ConditionPre c w l d condition budget ->
  BranchTriple (compileS c path (AguaL.Ite condition (AguaL.Stop (AguaL.Const (W 0))) AguaL.Skip)) "ca_error"%string value
    (fun t=>t=d) (fun t=>ConditionFrame c d condition t).
Proof.
  intros Eval P; rewrite compile_ite_zero; replace value with (Bool.eqb value true) at 1 by (destruct value; reflexivity).
  eapply compileCondition_correct; [exact Eval|exact P].
Qed.
Theorem preload_abort d k : Triple [movRI RBX k] (fun t=>t=d) (fun t=>t=setReg d RBX k).
Proof.
  eapply triple_weaken with (P:=fun t=>setReg t RBX (W (S k))=setReg d RBX k) (Q:=fun t=>t=setReg d RBX k);
    [intros t Eq; subst t; rewrite word_signed_roundtrip; reflexivity|intros t Eq; exact Eq|
     exact (@triple_movRI RBX (S k) (fun t=>t=setReg d RBX k))].
Qed.
Definition conditionalAbortRegisters c := regUnion (oneReg RBX) (fun r=>In r (pool c)).
Theorem compile_ite_abort_correct c w l d path condition value budget k :
  eqb k (W 0)=false -> rbxFree c=true -> AguaL.evalC condition l=AguaL.Ok value -> ConditionPre c w l d condition budget ->
  BranchTriple (compileS c path (AguaL.Ite condition (AguaL.Stop (AguaL.Const k)) AguaL.Skip)) "ca_abort"%string value
    (fun t=>t=d) (fun t=>FullFrame (conditionalAbortRegisters c) (regionOf (genContext c) d condition 0) d t /\ regs t RBX=k).
Proof.
  intros Nonzero Free Eval P; rewrite (@compile_ite_abort c path condition k Nonzero Free).
  eapply triple_branch_bind; [exact (@preload_abort d k)|].
  intros mid Eq; change (mid=setReg d RBX k) in Eq; subst mid; replace value with (Bool.eqb value true) at 1 by (destruct value; reflexivity).
  eapply branch_weaken with (Q:=fun t=>ConditionFrame c (setReg d RBX k) condition t);
    [intros t Eq; exact Eq| |eapply compileCondition_correct;
      [exact Eval|apply condition_pre_rbx; [exact Free|exact P]]].
  intros out F; split.
  - unfold ConditionFrame,regionOf in F; cbn [regs setReg] in F; rewrite putReg_other in F by discriminate.
    eapply full_trans_same.
    + apply full_from_register; eapply rf_weaken; [intros r R; left; exact R|apply rf_reg].
    + eapply full_weaken; [intros r R; right; exact R|intros q Q; exact Q|exact F].
  - rewrite (full_regs F RBX (@pool_no_rbx c)); cbn [regs setReg]; apply putReg_same.
Qed.
Theorem compile_ite_zero_error c w l d path condition err budget :
  AguaL.evalC condition l=AguaL.Error err -> ConditionPre c w l d condition budget -> Analysis (genContext c) l ->
  err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Ite condition (AguaL.Stop (AguaL.Const (W 0))) AguaL.Skip)) "ca_error"%string (fun t=>t=d).
Proof. intros Eval P Analysis; rewrite compile_ite_zero; eapply compileCondition_error; eauto. Qed.
Theorem compile_ite_abort_error c w l d path condition err budget k :
  eqb k (W 0)=false -> rbxFree c=true -> AguaL.evalC condition l=AguaL.Error err ->
  ConditionPre c w l d condition budget -> Analysis (genContext c) l ->
  err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Ite condition (AguaL.Stop (AguaL.Const k)) AguaL.Skip)) "ca_error"%string (fun t=>t=d).
Proof.
  intros Nonzero Free Eval P Analysis; rewrite (@compile_ite_abort c path condition k Nonzero Free).
  destruct (@compileCondition_error c w l (setReg d RBX k) (child path 3) condition err true "ca_abort"%string budget
    Eval (@condition_pre_rbx c w l d condition budget k Free P) Analysis) as [Err Exit].
  split; [exact Err|eapply exits_prefix; [exact (@preload_abort d k)|]].
  intros mid Eq; change (mid=setReg d RBX k) in Eq; subst mid; exact Exit.
Qed.
Print Assumptions compile_ite_abort_correct.
Print Assumptions compile_ite_abort_error.
End AguaLConditionalAbort.
