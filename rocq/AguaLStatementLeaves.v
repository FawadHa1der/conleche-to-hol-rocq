(** Proved concrete data/break/loop, Return and abort contracts feed the
    full statement continuation interface. All real exit labels are retained. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64BranchHoare AguaL AguaLTemps AguaLActualTemps AguaLCompileContext AguaLCompilerWF AguaLTable
  AguaLControlContract AguaLStatementContract AguaLFramedState AguaLPhysicalLayout AguaLPhysicalReturn AguaLPhysicalAbort AguaLSimpleCommands.
Import X64Words X64 X64Hoare X64BranchHoare AguaLTemps AguaLActualTemps AguaLCompileContext AguaLCompilerWF AguaLTable
  AguaLControlContract AguaLStatementContract AguaLFramedState AguaLPhysicalLayout AguaLPhysicalReturn AguaLPhysicalAbort AguaLSimpleCommands.
Set Implicit Arguments.
Module AguaLStatementLeaves.
Theorem control_statement G c path p fuel l d F budget s : ControlRefines G c path p fuel l d F budget s ->
  StatementRefines G c path p fuel l d F budget s.
Proof.
  intros Correct prog h k K Code Conts; eapply Correct; [exact Code|]; constructor.
  - intros last u Run Frame Post; eapply statement_normal; eauto.
  - intros last u Run Frame Post; eapply statement_break; eauto.
  - intros u Run Post; eapply statement_error; [exact Conts|exact Run|apply plain_bounds|exact Post].
  - intros u Post; eapply statement_exhausted; eauto.
Qed.
Theorem return_statement G c path p fuel l d F budget es : LayoutOk G -> FramedState G c l d F budget ->
  forallb (exprWF (localsCount c) (layoutTable G)) es=true ->
  (List.length es<=resultCount c<=nres (layoutTable G))%nat ->
  (tempsS (allocation c) (resultCount c) (AguaL.Return es)<=budget)%nat ->
  StatementRefines G c path p fuel l d F budget (AguaL.Return es).
Proof.
  intros L State WF Count Bound prog h k K Code Conts; pose proof (@physical_return G c path l d F budget es L State WF Count Bound) as Correct.
  destruct (AguaL.evalArgs es l) as [vs|err] eqn:Run.
  - eapply Correct; [exact Code|reflexivity|]; intros u [Memory [Post Result]].
    eapply statement_return; [exact Conts| |exact Memory|exact Post|exact Result].
    cbn [AguaL.step]; rewrite Run; reflexivity.
  - destruct Correct as [Error Exit]; subst err; eapply Exit; [exact Code|reflexivity|].
    intros u [_ Post]; eapply statement_error; [exact Conts| |apply plain_bounds|exact Post].
    cbn [AguaL.step]; rewrite Run; reflexivity.
Qed.
Theorem abort_statement G c path p fuel l d F budget e : LayoutOk G -> FramedState G c l d F budget ->
  exprWF (localsCount c) (layoutTable G) e=true -> (tempsE e<=budget)%nat ->
  StatementRefines G c path p fuel l d F budget (AguaL.Stop e).
Proof.
  intros L State WF Bound prog h k K Code Conts; pose proof (@physical_abort G c path l d F budget e L State WF Bound) as Correct.
  destruct (AguaL.evalE e l) as [v|err] eqn:Run.
  - eapply Correct; [exact Code|reflexivity|]; intros u [Post Value]; unfold abortTarget; destruct (zeroStop e) eqn:Zero.
    + eapply statement_error; [exact Conts| |apply plain_abort; exact Value|exact Post].
      cbn [AguaL.step]; rewrite Run; reflexivity.
    + eapply statement_abort; [exact Conts| |exact Post|exact Value].
      cbn [AguaL.step]; rewrite Run; reflexivity.
  - destruct Correct as [Error Exit]; subst err; eapply Exit; [exact Code|reflexivity|].
    intros u Post; eapply statement_error; [exact Conts| |apply plain_bounds|exact Post].
    cbn [AguaL.step]; rewrite Run; reflexivity.
Qed.
Print Assumptions return_statement.
Print Assumptions abort_statement.
End AguaLStatementLeaves.
