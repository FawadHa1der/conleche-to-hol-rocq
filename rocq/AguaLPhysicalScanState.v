(** Complete physical Scan8 refinement from WF and FramedState. The actual
    byte/classification loop, assignment/cache update, and both range errors
    preserve the caller's protected memory. No range oracle is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame X64Ownership X64BranchHoare AguaL AguaLTemps AguaLBce AguaLBcePost
  AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLLocalState AguaLTableState AguaLEvaluationState AguaLStackState AguaLStateContext
  AguaLCompilerState AguaLFlowState AguaLWFBulkInputs AguaLScanCommand AguaLScanResultFrames AguaLScanAdvance AguaLWFScan
  AguaLLocalUpdate AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRelative AguaLPhysicalStackFit AguaLTemporaryFit
  AguaLPhysicalLocalPost AguaLPhysicalGlobalState AguaLProtectedMemory AguaLStatementPost AguaLFramedState AguaLPhysicalNormal.
Import ListNotations X64Words X64 X64Hoare X64RegFrame X64Ownership X64BranchHoare AguaLTemps AguaLBce AguaLBcePost
  AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLLocalState AguaLTableState AguaLEvaluationState AguaLStackState AguaLStateContext
  AguaLCompilerState AguaLFlowState AguaLWFBulkInputs AguaLScanCommand AguaLScanResultFrames AguaLScanAdvance AguaLWFScan
  AguaLLocalUpdate AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRelative AguaLPhysicalStackFit AguaLTemporaryFit
  AguaLPhysicalLocalPost AguaLPhysicalGlobalState AguaLProtectedMemory AguaLStatementPost AguaLFramedState AguaLPhysicalNormal.
Set Implicit Arguments.
Module AguaLPhysicalScanState.
Theorem physical_scan G c path p fuel l d F budget x s i e classes : LayoutOk G -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.Scan8 x s i e classes)=true ->
  PhysicalNormal G c path p fuel l d F budget (AguaL.Scan8 x s i e classes).
Proof.
  intros L State WF; pose proof (framed_evaluation State) as Eval; pose proof (evaluation_table Eval) as Table.
  destruct (@scanWF_parts p (localsCount c) (layoutTable G) x s i e classes WF) as [X [Source [I [E [Size ClassWF]]]]].
  destruct (@byteWF_inputs c (layoutTable G) _ l d s i e Table (evaluation_locals Eval) Source I E) as [index [endValue [IE [EE Inputs]]]].
  pose proof (@table_literal c (layoutTable G) _ l d classes Table ClassWF) as [_ Classes].
  pose proof (@compile_scan_result_frame c path p (AguaL.exec p fuel) _ l x s i e classes d index endValue
    (evaluation_allocation Eval) IE EE Inputs Size Classes
    (@locals_owned c l d x (evaluation_locals Eval) X) (evaluation_locals Eval) (evaluation_cache Eval) X (framed_locals_fit State)) as Correct.
  unfold PhysicalNormal; destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.Scan8 x s i e classes) l) as [[signal l']|err] eqn:Step.
  - destruct Correct as [Signal Correct]; rewrite Signal in Step; split; [exact Signal|].
    eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
    intros u [[Update [Locals Cache]] Keep].
    destruct (@fit_assignment_post G c (AguaL.heap l) d u F x (AguaL.Const (W 0)) L (framed_memory State)
      (framed_bounds State) (tmp_fit_zero (localsCount c) F 0) (framed_slots_fit State) X
      (evaluation_allocation Eval) (framed_control State) (local_update_frame Update) Keep) as [Memory Post].
    assert (Memory':MemRel G (AguaL.heap l') (dmem u)).
    { rewrite (@scan_step_heap p (AguaL.exec p fuel) l x s i e classes index endValue AguaL.Normal l' IE EE Step); exact Memory. }
    split; [|exact Post]; eapply framed_after with (c:=c) (l:=l) (d:=d);
      [repeat split; reflexivity|exact State| |exact Memory'|exact Post].
    constructor.
    + apply state_withFacts; eapply fit_stack_state; [exact L|exact Memory'|exact (framed_projection State)|
        rewrite (sp_table Post); exact (framed_table State)|eapply spost_frame_bounds; [exact (framed_bounds State)|exact Post]|
        exact (framed_locals_fit State)|exact (framed_temps_fit State)|exact (framed_slots_fit State)|exact Locals|
        exact (evaluation_allocation Eval)|exact Cache].
    + apply physical_relative_table; [exact L|rewrite (sp_table Post); exact (framed_table State)].
    + eapply flow_post; [exact (compiler_flow (framed_compiler State))|exact Step].
  - destruct Correct as [Error Exit]; split; [exact Error|]. eapply branch_weaken; [intros u Eq; exact Eq| |exact Exit].
    intros u Fm; constructor.
    + apply (rf_regs Fm); unfold scanRegs,regUnion,oneReg; intuition discriminate.
    + apply pres_unchanged,(rf_memory Fm).
Qed.
Print Assumptions physical_scan.
End AguaLPhysicalScanState.
