(** The full command context selects the exact condition compiler and scratch
    pool. This interface retains the physical frame and ca_error outcome. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64 X64FullFrame X64BranchHoare X64ExitHoare AguaL AguaLGen AguaLGenContract
  AguaLGenErrorContract AguaLCompileCond AguaLCondContract AguaLCondCorrect AguaLCondErrors AguaLBoundsOnly
  AguaLCompileContext AguaLCompileStmt.
Import ListNotations X64 X64FullFrame X64BranchHoare X64ExitHoare AguaLGen AguaLGenErrorContract
  AguaLCompileCond AguaLCondContract AguaLCondCorrect AguaLCondErrors AguaLBoundsOnly AguaLCompileContext AguaLCompileStmt.
Set Implicit Arguments.
Module AguaLConditionCommand.
Definition ConditionPre c w l d condition budget := Pre (genContext c) w l d condition RAX (tl (pool c)) 0 budget.
Definition ConditionFrame c d condition t := FullFrame (fun r=>In r (pool c)) (regionOf (genContext c) d condition 0) d t.
Lemma pool_cons c : pool c=RAX::tl (pool c).
Proof. reflexivity. Qed.
Theorem compileCondition_correct c w l d path condition value pol target budget :
  AguaL.evalC condition l=AguaL.Ok value -> ConditionPre c w l d condition budget ->
  BranchTriple (compileCondition c path condition pol target) target (Bool.eqb value pol)
    (fun t=>t=d) (fun t=>ConditionFrame c d condition t).
Proof.
  intros Eval P; unfold compileCondition,ConditionFrame.
  change (BranchTriple (compileC (genContext c) (functionName c) (RAX::tl (pool c)) path condition pol target 0)
    target (Bool.eqb value pol) (fun t=>t=d)
    (fun t=>FullFrame (AguaLGenContract.allowed RAX (tl (pool c))) (regionOf (genContext c) d condition 0) d t)).
  exact (@compileC_correct (genContext c) w l condition (functionName c) path RAX (tl (pool c)) pol target 0 budget d value Eval P).
Qed.
Theorem compileCondition_error c w l d path condition err pol target budget :
  AguaL.evalC condition l=AguaL.Error err -> ConditionPre c w l d condition budget -> Analysis (genContext c) l ->
  err=AguaL.OutOfBounds /\ Exits (compileCondition c path condition pol target) "ca_error"%string (fun t=>t=d).
Proof.
  intros Eval P Analysis; split; [eapply evalC_error_is_bounds; exact Eval|].
  exact (@compileC_error_correct (genContext c) w l condition (functionName c) path RAX (tl (pool c)) pol target 0 budget d err Eval P Analysis).
Qed.
Print Assumptions compileCondition_correct.
Print Assumptions compileCondition_error.
End AguaLConditionCommand.
