(** Complete protected Return refinement from WF and the actual physical
    frame, including every optimized selector, arbitrary result arity,
    partial-evaluation errors, and the exact register/table result ABI. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64FullFrame X64FullExit X64Ownership X64BranchHoare X64BranchOwnership
  AguaL AguaLActualTemps AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLTable AguaLFlowState AguaLCompilerState
  AguaLFramedState AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrameFit AguaLPhysicalPoolPost AguaLProtectedMemory AguaLStatementPost
  AguaLResultsContract AguaLReturnFallback AguaLDirectReturnContract AguaLArgsErrors AguaLActualReturn AguaLReturnWorkFrames
  AguaLActualReturnErrorFrames AguaLPhysicalReturnPre AguaLPhysicalReturnPost.
Import ListNotations X64Words X64 X64Hoare X64Frames X64FullFrame X64FullExit X64Ownership X64BranchHoare X64BranchOwnership
  AguaLActualTemps AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLTable AguaLFlowState AguaLCompilerState
  AguaLFramedState AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrameFit AguaLPhysicalPoolPost AguaLProtectedMemory AguaLStatementPost
  AguaLResultsContract AguaLReturnFallback AguaLDirectReturnContract AguaLArgsErrors AguaLActualReturn AguaLReturnWorkFrames
  AguaLActualReturnErrorFrames AguaLPhysicalReturnPre AguaLPhysicalReturnPost.
Set Implicit Arguments.
Module AguaLPhysicalReturn.
Definition ResultOut c vs d := (List.length vs<=resultCount c)%nat /\
  forall j,(j<resultCount c)%nat -> ResultAt c d j (nth j vs (W 0)).
Theorem physical_return_error_post G c l d u F budget : LayoutOk G -> FramedState G c l d F budget ->
  FullFrame (returnWork c) (directMemory c d budget) d u -> Keeps d u ->
  MemRel G (AguaL.heap l) (dmem u) /\ GPost G (frameTop d F) d u.
Proof.
  intros L State Frame Keep; split.
  - eapply physical_memory_full_frame; [exact L|exact (framed_memory State)| |exact Frame|exact Keep].
    eapply fit_temporary_stack; [exact L|exact (framed_bounds State)|exact (framed_temps_fit State)].
  - constructor.
    + apply (full_regs Frame),work_control_free; cbn [In]; auto.
    + eapply pres_of_frame; [exact Keep|exact Frame|].
      eapply fit_temporary_writable; [exact L|exact (framed_bounds State)|exact (framed_temps_fit State)].
Qed.
Theorem physical_return G c path l d F budget es : LayoutOk G -> FramedState G c l d F budget ->
  forallb (exprWF (localsCount c) (layoutTable G)) es=true ->
  (List.length es<=resultCount c<=nres (layoutTable G))%nat ->
  (tempsS (allocation c) (resultCount c) (AguaL.Return es)<=budget)%nat ->
  match AguaL.evalArgs es l with
  | AguaL.Ok vs=>BranchTriple (compileS c path (AguaL.Return es)) (returnLabel c) true (fun u=>u=d)
      (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ SPost G F d u /\ ResultOut c vs u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ BranchTriple (compileS c path (AguaL.Return es)) "ca_error"%string true (fun u=>u=d)
      (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ GPost G (frameTop d F) d u)
  end.
Proof.
  intros L State WF [Arity Count] Bound.
  pose proof (@physical_return_pre G c l d F budget es L State WF Count Bound) as Pre.
  pose proof (flow_analysis (compiler_flow (framed_compiler State))) as Analysis.
  destruct (AguaL.evalArgs es l) as [vs|err] eqn:Run.
  - pose proof (@compile_return_actual_correct c _ l d path es vs budget Run Pre Analysis) as Correct.
    eapply branch_weaken; [intros u Eq; exact Eq| |exact (@branch_keeps _ _ _ _ _ d eq_refl Correct)].
    intros u [Returned Keep]; destruct (@physical_return_post G c l d u F budget es L State Count Bound (actual_return_frame Returned) Keep) as [Memory Post].
    split; [exact Memory|split; [exact Post|split]].
    + rewrite (@evalArgs_length es l vs Run); exact Arity.
    + exact (actual_return_values Returned).
  - split; [eapply evalArgs_error_is_bounds,Run|].
    pose proof (@compile_return_actual_error_frame c _ l d path es err budget Run Pre Analysis) as Exit.
    eapply branch_weaken; [intros u Eq; exact Eq| |exact (full_exits_keeps Exit)].
    intros u [Frame Keep]; eapply physical_return_error_post; [exact L|exact State|exact Frame|exact Keep].
Qed.
Print Assumptions physical_return.
End AguaLPhysicalReturn.
