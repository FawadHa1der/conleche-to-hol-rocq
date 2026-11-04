(** Full physical assignment refinement for every exact selector, including
    cached-tier refresh, allocated destinations and unallocated local slots. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64FullFrame X64Ownership X64FullExit X64BranchHoare
  AguaL AguaLTemps AguaLBce AguaLBcePost AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLEvaluationState AguaLStackState
  AguaLWFSet AguaLAssignmentCommand AguaLAssignmentState AguaLAssignmentErrorFrames AguaLLocalUpdate AguaLLocalState
  AguaLAllocationFacts AguaLReservedFrameRegisters AguaLTier AguaLTable AguaLFlowState AguaLStateContext AguaLCompilerState
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalStackFit
  AguaLPhysicalMemoryState AguaLPhysicalRelative AguaLPhysicalLocalPost AguaLStatementPost AguaLPhysicalGlobalState.
Import ListNotations X64Words X64 X64Hoare X64FullFrame X64Ownership X64FullExit X64BranchHoare
  AguaLTemps AguaLBce AguaLBcePost AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLEvaluationState AguaLStackState
  AguaLWFSet AguaLAssignmentCommand AguaLAssignmentState AguaLAssignmentErrorFrames AguaLLocalUpdate AguaLLocalState
  AguaLAllocationFacts AguaLReservedFrameRegisters AguaLTier AguaLTable AguaLFlowState AguaLStateContext AguaLCompilerState
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalStackFit
  AguaLPhysicalMemoryState AguaLPhysicalRelative AguaLPhysicalLocalPost AguaLStatementPost AguaLPhysicalGlobalState.
Set Implicit Arguments.
Module AguaLPhysicalAssignmentState.
Theorem physical_assign_state G c path p fuel l d F budget x e : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  LocalsFit c -> TmpFit (localsCount c) F 0 budget -> SlotFit c F ->
  LocalsAt c l d -> AllocationGood c -> ControlAllocation c -> CachedTier (exprContext c) l d -> FlowState c l ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.Assign x e)=true -> (tempsE e<=budget)%nat ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.Assign x e) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.Assign x e)) (fun u=>u=d)
      (fun u=>CompilerState (withFacts c (postF (boundsFacts c) (AguaL.Assign x e))) (layoutTable G) (layoutWorld G) l' u budget /\
        MemRel G (AguaL.heap l') (dmem u) /\ SPost G F d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ BranchTriple (compileS c path (AguaL.Assign x e)) "ca_error"%string true (fun u=>u=d)
      (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ GPost G (frameTop d F) d u)
  end.
Proof.
  intros L M T R Bounds Local Fit Slots Loc Alloc Control Cache Flow WF Bound.
  pose proof (@fit_compiler_state G c l d F budget L M T R Bounds Local Fit Slots Loc Alloc Cache Flow) as State.
  pose proof (compiler_stack State) as Stack; pose proof (stack_evaluation Stack) as Eval.
  cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [X WF]; apply Nat.ltb_lt in X.
  pose proof (@evaluation_assignment_pre c (layoutTable G) (layoutWorld G) l d budget x e Eval (compiler_relative State) X WF Bound) as Pre.
  assert (EFit:TmpFit (localsCount c) F 0 (tempsE e)) by (eapply tmp_fit_mono; [exact Fit|exact Bound]).
  cbn [AguaL.step]; destruct (AguaL.evalE e l) as [value|err] eqn:E; cbn [AguaL.bind].
  - split; [reflexivity|].
    pose proof (@compile_assign_state c (layoutWorld G) l d path x e value budget E Pre Alloc Loc X) as Correct.
    eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
    intros u [[Update [Loc' Cache']] Keep].
    destruct (@fit_assignment_post G c (AguaL.heap l) d u F x e L M Bounds EFit Slots X Alloc Control (local_update_frame Update) Keep) as [M' Post].
    split; [|split; [exact M'|exact Post]]. constructor.
    + apply state_withFacts; eapply fit_stack_state; [exact L|exact M'|exact T|rewrite (sp_table Post); exact R|
        eapply spost_frame_bounds; eauto|exact Local|exact Fit|exact Slots|exact Loc'|exact Alloc|exact Cache'].
    + apply physical_relative_table; [exact L|rewrite (sp_table Post); exact R].
    + eapply flow_post with (p:=p) (fuel:=fuel); [exact Flow|]; cbn [AguaL.step]; rewrite E; reflexivity.
  - destruct (@compile_assign_error_frame c (layoutWorld G) l d path x e err budget p (AguaL.exec p fuel)
      ltac:(cbn [AguaL.step]; rewrite E; reflexivity) Pre (@compiler_analysis c (layoutTable G) (layoutWorld G) l d budget State)) as [Error Exit].
    split; [exact Error|]. eapply branch_weaken; [intros u Eq; exact Eq| |exact (full_exits_keeps Exit)].
    intros u [Fm Keep]; destruct (@fit_assignment_post G c (AguaL.heap l) d u F x e L M Bounds EFit Slots X Alloc Control
      (@full_weaken _ _ _ _ d u (fun r H=>H) (fun q H=>or_introl H) Fm) Keep) as [M' Post].
    split; [exact M'|apply spost_gpost,Post].
Qed.
Print Assumptions physical_assign_state.
End AguaLPhysicalAssignmentState.
