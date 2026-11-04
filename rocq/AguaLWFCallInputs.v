(** All real argument-preparation inputs from shared compiler state and
    expression WF. Calling functions have the actual empty allocation and
    absent tier cache; these conditions are explicit at this interface. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames AguaL AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLCompilerWF
  AguaLTableState AguaLEvaluationState AguaLStackState AguaLCompilerState AguaLWFExprFacts AguaLWFExprSafe AguaLWFLayouts AguaLWFLeafSafe
  AguaLWFPool AguaLCommandRegisters AguaLRegisterArgsContract AguaLCallArguments AguaLTightCallArguments AguaLWFReturnInputs.
Import ListNotations X64Words X64 X64Frames AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLCompilerWF
  AguaLTableState AguaLEvaluationState AguaLStackState AguaLCompilerState AguaLWFExprFacts AguaLWFExprSafe AguaLWFLayouts AguaLWFLeafSafe
  AguaLWFPool AguaLCommandRegisters AguaLRegisterArgsContract AguaLCallArguments AguaLTightCallArguments AguaLWFReturnInputs.
Set Implicit Arguments.
Module AguaLWFCallInputs.
Lemma arguments_distinct : NoDup argRegs.
Proof. repeat constructor; cbn [argRegs In]; intuition discriminate. Qed.
Lemma arguments_reserved r : In r argRegs -> ~scratch r /\ r<>RSP /\ r<>R15.
Proof. cbn [argRegs In]; unfold scratch; intuition congruence. Qed.
Theorem compiler_register_args_pre c t w l d args budget : CompilerState c t w l d budget ->
  allocation c=[] -> tierVariable c=None -> forallb (exprWF (localsCount c) t) args=true ->
  (List.length args<=List.length argRegs)%nat -> (tempsEs args<=budget)%nat ->
  RegArgsPre c w l d (pool c) argRegs args budget.
Proof.
  intros Compiler Alloc Tier WF Count Bound; pose proof (stack_evaluation (compiler_stack Compiler)) as Eval.
  rewrite forallb_forall in WF; constructor.
  - exact Alloc.
  - exact Tier.
  - exact Count.
  - apply arguments_distinct.
  - apply arguments_reserved.
  - auto.
  - apply pool_distinct.
  - exact Bound.
  - exact (evaluation_fit Eval).
  - exact (evaluation_reserved Eval).
  - intros e In; eapply exprWF_facts; [exact (evaluation_table Eval)|exact (evaluation_locals Eval)|apply WF,In].
  - intros e In; eapply exprWF_safe; [exact (table_projection (evaluation_table Eval))|exact (evaluation_allocation Eval)| | |apply WF,In].
    + eapply table_safe_mono; [|exact (evaluation_separate Eval)]. unfold regArgsMem; apply temp_mono; lia.
    + unfold regArgsMem; apply locals_temp_safe; pose proof (evaluation_fit Eval); lia.
  - intros e In; eapply exprWF_layouts; [exact (table_projection (evaluation_table Eval))|apply WF,In].
  - eapply relative_table_facts; [exact (table_projection (evaluation_table Eval))|exact (compiler_relative Compiler)].
Qed.
Theorem compiler_call_args_pre c t w l d args budget : CompilerState c t w l d budget ->
  allocation c=[] -> tierVariable c=None -> forallb (exprWF (localsCount c) t) args=true ->
  (callArgumentTemps args<=budget)%nat -> CallArgsPre c w l d args budget.
Proof.
  intros Compiler Alloc Tier WF Bound; unfold CallArgsPre,callArgumentTemps in *; destruct (registerArguments args) eqn:Mode.
  - apply compiler_register_args_pre with (t:=t); [exact Compiler|exact Alloc|exact Tier|exact WF| |exact Bound].
    unfold registerArguments in Mode; apply Nat.leb_le,Mode.
  - eapply evaluation_args_pre; [exact (stack_evaluation (compiler_stack Compiler))|exact WF|exact Bound].
Qed.
Print Assumptions compiler_call_args_pre.
End AguaLWFCallInputs.
