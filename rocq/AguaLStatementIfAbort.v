(** Both exact if-abort optimizations satisfy full continuations. A nonzero
    code is preloaded into RBX only after the actual allocation check; the
    condition preserves that value and the complete physical state. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words X64 X64Hoare X64FullFrame X64BranchHoare AguaL AguaLTemps AguaLCompileCond AguaLCompileExpr
  AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLIfCommand AguaLConditionalAbort AguaLFreeAbortRegister
  AguaLFramedState AguaLFramedCondition AguaLFramedConditionRegisters AguaLFramedAbortRegister AguaLStatementPost
  AguaLPhysicalLayout AguaLControlFrame AguaLStatementContract.
Import ListNotations X64Words X64 X64Hoare X64FullFrame X64BranchHoare AguaLTemps AguaLCompileCond AguaLCompileExpr
  AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLIfCommand AguaLConditionalAbort AguaLFreeAbortRegister
  AguaLFramedState AguaLFramedCondition AguaLFramedConditionRegisters AguaLFramedAbortRegister AguaLStatementPost
  AguaLPhysicalLayout AguaLControlFrame AguaLStatementContract.
Set Implicit Arguments.
Module AguaLStatementIfAbort.
Theorem statement_if_zero G c path p fuel l d F budget condition : LayoutOk G -> FramedState G c l d F budget ->
  condWF (localsCount c) (layoutTable G) condition=true -> (tempsC condition<=budget)%nat ->
  StatementRefines G c path p fuel l d F budget (AguaL.Ite condition (AguaL.Stop (AguaL.Const (W 0))) AguaL.Skip).
Proof.
  intros L Initial WF Bound prog h k K Code Conts; rewrite compile_ite_zero in Code,Conts.
  pose proof (@framed_condition G c (child path 3) l d F budget condition true "ca_error"%string L Initial WF Bound) as Cond.
  destruct (AguaL.evalC condition l) as [[]|err] eqn:E.
  - eapply Cond; [exact Code|reflexivity|]; intros u [Frame Post].
    eapply statement_error; [exact Conts| |apply plain_abort; reflexivity|apply spost_gpost,Post].
    cbn [AguaL.step]; rewrite E; reflexivity.
  - eapply Cond; [exact Code|reflexivity|]; intros u [Frame Post].
    eapply statement_normal; [exact Conts| | |exact Post].
    + cbn [AguaL.step]; rewrite E; reflexivity.
    + eapply control_frame_context with (c:=branchContext c condition false); [repeat split; reflexivity|apply framed_control_frame,Frame].
  - destruct Cond as [Error Exit]; subst err; eapply Exit; [exact Code|reflexivity|].
    intros u Post; eapply statement_error; [exact Conts| |apply plain_bounds|exact Post]; cbn [AguaL.step]; rewrite E; reflexivity.
Qed.
Theorem statement_if_abort G c path p fuel l d F budget condition value : LayoutOk G -> FramedState G c l d F budget ->
  condWF (localsCount c) (layoutTable G) condition=true -> (tempsC condition<=budget)%nat ->
  eqb value (W 0)=false -> rbxFree c=true ->
  StatementRefines G c path p fuel l d F budget (AguaL.Ite condition (AguaL.Stop (AguaL.Const value)) AguaL.Skip).
Proof.
  intros L Initial WF Bound Nonzero Free prog h k K Code Conts; rewrite (@compile_ite_abort c path condition value Nonzero Free) in Code,Conts.
  rewrite List.length_app,Nat.add_assoc in Conts.
  eapply (@preload_abort d value); [eapply segment_app_left; exact Code|reflexivity|].
  intros mid Eq; subst mid; pose proof (@preload_spost G F d value) as Before.
  pose proof (@framed_condition_registers G c (child path 3) l (setReg d RBX value) F budget condition true "ca_abort"%string
    L (@framed_preload G c l d F budget value L Initial Free) WF Bound) as Cond.
  destruct (AguaL.evalC condition l) as [[]|err] eqn:E.
  - eapply Cond; [eapply segment_app_right; exact Code|reflexivity|]; intros u [Fm [Frame Post]].
    eapply statement_abort; [exact Conts| |eapply spost_trans_g; [exact Before|apply spost_gpost,Post]|].
    + cbn [AguaL.step]; rewrite E; reflexivity.
    + rewrite (full_regs Fm RBX (@pool_no_rbx c)); cbn [regs setReg]; apply putReg_same.
  - eapply Cond; [eapply segment_app_right; exact Code|reflexivity|]; intros u [Fm [Frame Post]].
    eapply statement_normal; [exact Conts| | |eapply spost_trans; [exact Before|exact Post]].
    + cbn [AguaL.step]; rewrite E; reflexivity.
    + eapply control_frame_context with (c:=branchContext c condition false); [repeat split; reflexivity|apply framed_control_frame,Frame].
  - destruct Cond as [Error Exit]; subst err; eapply Exit; [eapply segment_app_right; exact Code|reflexivity|].
    intros u Post; eapply statement_error; [exact Conts| |apply plain_bounds|eapply spost_trans_g; [exact Before|exact Post]].
    cbn [AguaL.step]; rewrite E; reflexivity.
Qed.
Lemma special_abort_parts c a b : specialAbortIte c a b=true ->
  exists value,a=AguaL.Stop (AguaL.Const value) /\ b=AguaL.Skip /\ (eqb value (W 0)=true \/ rbxFree c=true).
Proof.
  destruct a; try discriminate; destruct e; try discriminate; destruct b; try discriminate.
  cbn [specialAbortIte]; destruct (eqb w (W 0)) eqn:Zero; intro H; exists w; repeat split; auto.
Qed.
Print Assumptions statement_if_zero.
Print Assumptions statement_if_abort.
End AguaLStatementIfAbort.
