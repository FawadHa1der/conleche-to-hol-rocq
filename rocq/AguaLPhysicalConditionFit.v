(** Total exact compileCondition from WF and the physical stack/table relation.
    Both Boolean exits preserve MemRel/SPost, and every error exit preserves
    MemRel/GPost, including optimized and short-circuit evaluation paths. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64FullFrame X64BranchHoare X64BranchOwnership X64FullExit
  AguaL AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLCompilerWF AguaLEvaluationState AguaLStackState AguaLFlowState AguaLCondContract AguaLConditionCommand
  AguaLCondErrorFrames AguaLBoundsOnly AguaLWFCondition AguaLWFConditionRefinement
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalRelative AguaLPhysicalFrame AguaLPhysicalStackState
  AguaLPhysicalPoolPost AguaLStatementPost AguaLTemporaryFit AguaLPhysicalFrameFit AguaLPhysicalStackFit AguaLPhysicalPoolFit.
Import ListNotations X64Words X64 X64FullFrame X64BranchHoare X64BranchOwnership X64FullExit
  AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLCompilerWF AguaLEvaluationState AguaLStackState AguaLFlowState AguaLCondContract AguaLConditionCommand
  AguaLCondErrorFrames AguaLBoundsOnly AguaLWFCondition AguaLWFConditionRefinement
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalRelative AguaLPhysicalFrame AguaLPhysicalStackState
  AguaLPhysicalPoolPost AguaLStatementPost AguaLTemporaryFit AguaLPhysicalFrameFit AguaLPhysicalStackFit AguaLPhysicalPoolFit.
Set Implicit Arguments.
Module AguaLPhysicalConditionFit.
Theorem fit_physical_condition G c path l d F budget condition pol target : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  LocalsFit c -> TmpFit (localsCount c) F 0 budget -> SlotFit c F -> LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d -> FlowState c l ->
  condWF (localsCount c) (layoutTable G) condition=true -> (tempsC condition<=budget)%nat ->
  match AguaL.evalC condition l with
  | AguaL.Ok value=>BranchTriple (compileCondition c path condition pol target) target (Bool.eqb value pol) (fun u=>u=d)
      (fun u=>ConditionFrame c d condition u /\ MemRel G (AguaL.heap l) (dmem u) /\ SPost G F d u /\
        StackState c (layoutTable G) (layoutWorld G) l u budget)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\
      BranchTriple (compileCondition c path condition pol target) "ca_error"%string true (fun u=>u=d)
        (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ GPost G (frameTop d F) d u)
  end.
Proof.
  intros L M T R Bounds Local Fit Slots Loc Alloc Cache Flow WF Bound.
  pose proof (@fit_stack_state G c l d F budget L M T R Bounds Local Fit Slots Loc Alloc Cache) as State.
  pose proof (@physical_relative_table G d L R) as Rel.
  pose proof (flow_analysis Flow) as Analysis.
  pose proof (@well_formed_condition c (layoutTable G) path (layoutWorld G) l d budget condition pol target State Rel Analysis WF Bound) as Correct.
  destruct (AguaL.evalC condition l) as [value|err] eqn:Run.
  - eapply branch_weaken; [intros u Eq; exact Eq| |exact (@branch_keeps _ _ _ _ _ d eq_refl Correct)].
    intros u [[Fm State'] Keep]; split; [exact Fm|].
    destruct (@fit_pool_post G c (AguaL.heap l) d u F 0 (tempsC condition) L M Bounds (tmp_fit_mono Fit Bound) Fm Keep) as [M' Post].
    auto.
  - split; [eapply evalC_error_is_bounds,Run|].
    pose proof (@evaluation_condition_pre c (layoutTable G) (layoutWorld G) l d budget condition
      (stack_evaluation State) Rel WF Bound) as P.
    pose proof (@compileC_error_correct (genContext c) (layoutWorld G) l condition (functionName c) path RAX (tl (pool c))
      pol target 0 budget d err Run P Analysis) as Exit.
    change (FullExits (compileCondition c path condition pol target) "ca_error"%string
      (fun r=>In r (pool c)) (regionOf (genContext c) d condition 0) d) in Exit.
    eapply branch_weaken; [intros u Eq; exact Eq| |exact (full_exits_keeps Exit)].
    intros u [Fm Keep]; destruct (@fit_pool_post G c (AguaL.heap l) d u F 0 (tempsC condition)
      L M Bounds (tmp_fit_mono Fit Bound) Fm Keep) as [M' Post].
    split; [exact M'|apply spost_gpost,Post].
Qed.
Print Assumptions fit_physical_condition.
End AguaLPhysicalConditionFit.
