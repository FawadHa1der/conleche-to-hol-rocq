(** Expression-list observations for actual argument and optimized return
    lowering. All observations and temporary separation come from shared
    WF/table/local state, including the smaller direct-return budget. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLCompilerWF AguaLTableState
  AguaLWFExprFacts AguaLWFExprSafe AguaLWFLayouts AguaLWFLeafSafe AguaLEvaluationState AguaLWFPool AguaLCompilerState
  AguaLCommandRegisters AguaLArgsContract AguaLDirectReturnContract AguaLReturnInitial AguaLCompileValues.
Import ListNotations X64Words X64 AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLCompilerWF AguaLTableState
  AguaLWFExprFacts AguaLWFExprSafe AguaLWFLayouts AguaLWFLeafSafe AguaLEvaluationState AguaLWFPool AguaLCompilerState
  AguaLCommandRegisters AguaLArgsContract AguaLDirectReturnContract AguaLReturnInitial AguaLCompileValues.
Set Implicit Arguments.
Module AguaLWFReturnInputs.
Theorem evaluation_args_pre c t w l d budget i es : EvaluationState c t w l d budget ->
  forallb (exprWF (localsCount c) t) es=true -> (tempsArgs i es<=budget)%nat ->
  ArgsPre (exprContext c) w l d i es budget.
Proof.
  intros Eval WF Bound; rewrite forallb_forall in WF; constructor.
  - exact Bound.
  - exact (evaluation_fit Eval).
  - exact (evaluation_reserved Eval).
  - intros e In; eapply exprWF_facts; [exact (evaluation_table Eval)|exact (evaluation_locals Eval)|apply WF,In].
  - intros e In; assert (Start:(i<=tempsArgs i es)%nat) by (destruct es; [contradiction|cbn [tempsArgs]; lia]); eapply exprWF_safe; [exact (table_projection (evaluation_table Eval))|exact (evaluation_allocation Eval)| | |apply WF,In].
    + eapply table_safe_mono; [|exact (evaluation_separate Eval)]. unfold argsRegion; cbn [localCount exprContext]; apply temp_mono; lia.
    + unfold argsRegion; cbn [localCount exprContext]; apply locals_temp_safe; pose proof (evaluation_fit Eval); lia.
  - intros e In; eapply exprWF_layouts; [exact (table_projection (evaluation_table Eval))|apply WF,In].
  - exact (evaluation_cache Eval).
Qed.
Theorem compiler_direct_pre c t w l d budget first es : CompilerState c t w l d budget ->
  forallb (exprWF (localsCount c) t) (first::es)=true -> retOk (allocation c) (first::es) (resultCount c)=true ->
  (tempsEs (first::es)<=budget)%nat -> DirectPre c w l d first es (pool c) 1 budget.
Proof.
  intros Compiler WF Selector Bound; pose proof (AguaLStackState.AguaLStackState.stack_evaluation (compiler_stack Compiler)) as Eval.
  destruct (@retOk_nonempty c first es (resultCount c) Selector) as [Count [Length Safe]]; rewrite forallb_forall in WF; constructor.
  - lia.
  - lia.
  - apply pool_distinct.
  - auto.
  - exact (evaluation_fit Eval).
  - exact (evaluation_reserved Eval).
  - intros e In; eapply evaluation_pool_pre; [exact Eval|exact (compiler_relative Compiler)|apply WF,In].
  - intros e In; eapply exprWF_safe; [exact (table_projection (evaluation_table Eval))|exact (evaluation_allocation Eval)|
      exact (evaluation_separate Eval)| |apply WF,In].
    unfold directMemory; apply locals_temp_safe; pose proof (evaluation_fit Eval); lia.
  - intros e In; eapply exprWF_layouts; [exact (table_projection (evaluation_table Eval))|apply WF,In].
  - exact Bound.
  - exact Safe.
Qed.
Print Assumptions evaluation_args_pre.
Print Assumptions compiler_direct_pre.
End AguaLWFReturnInputs.
