(** Total physical expression compilation, including the upstream protected
    caller-memory postcondition at actual ca_error jumps. *)
From Stdlib Require Import Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64BranchHoare
  AguaL AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLExprContract AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLCompilerWF AguaLEvaluationState AguaLBoundsOnly AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalFrame AguaLPhysicalEvaluation AguaLPhysicalErrorPost AguaLStatementPost.
Import X64Words X64 X64Hoare X64Frames X64BranchHoare
  AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLExprContract AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLCompilerWF AguaLEvaluationState AguaLBoundsOnly AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalFrame AguaLPhysicalEvaluation AguaLPhysicalErrorPost AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalExpression.
Theorem physical_expression_refines G c l d F budget e k : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  (localsCount c+budget<=F)%nat -> LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d ->
  exprWF (localsCount c) (layoutTable G) e=true -> (k+tempsE e<=budget)%nat ->
  match AguaL.evalE e l with
  | AguaL.Ok value=>Triple (compileE (exprContext c) e k) (fun u=>u=d)
      (fun u=>ValueFrame (footprint (exprContext c) d e k) d u value /\ MemRel G (AguaL.heap l) (dmem u) /\ SPost G F d u /\
        EvaluationState c (layoutTable G) (layoutWorld G) l u budget)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\
      BranchTriple (compileE (exprContext c) e k) "ca_error"%string true (fun u=>u=d)
        (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ GPost G (frameTop d F) d u)
  end.
Proof.
  intros L M T R B Fit Loc Alloc Cache WF Bound.
  pose proof (@physical_evaluation G c l d F budget e k L M T R B Fit Loc Alloc Cache WF Bound) as Eval.
  destruct (AguaL.evalE e l) as [value|err] eqn:Run; [exact Eval|split].
  - eapply evalE_error_is_bounds,Run.
  - eapply physical_error_gpost; eauto.
Qed.
Print Assumptions physical_expression_refines.
End AguaLPhysicalExpression.
