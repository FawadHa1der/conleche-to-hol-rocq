(** End-to-end physical simulation of the exact GSet command, with actual
    expression errors and store success, full source MemRel and SPost/GPost. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64BranchHoare X64JumpHoare
  AguaL AguaLTemps AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext AguaLCompileStmt AguaLGenContract AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLCompilerWF AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalExpressionFit AguaLPhysicalGlobalWrite AguaLStatementPost AguaLTemporaryFit.
Import ListNotations X64Words X64 X64Hoare X64Frames X64BranchHoare X64JumpHoare
  AguaLTemps AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext AguaLCompileStmt AguaLGenContract AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLCompilerWF AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalExpressionFit AguaLPhysicalGlobalWrite AguaLStatementPost AguaLTemporaryFit.
Set Implicit Arguments.
Module AguaLPhysicalGlobalCommand.
Theorem physical_gset_refines G c path p run l d F budget g e : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  LocalsFit c -> TmpFit (localsCount c) F 0 budget -> LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.GSet g e)=true -> (tempsE e<=budget)%nat ->
  match AguaL.step p run (AguaL.GSet g e) l with
  | AguaL.Ok (signal,last)=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.GSet g e)) (fun u=>u=d)
      (fun u=>MemRel G (AguaL.heap last) (dmem u) /\ SPost G F d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\
      BranchTriple (compileS c path (AguaL.GSet g e)) "ca_error"%string true (fun u=>u=d)
        (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ GPost G (frameTop d F) d u)
  end.
Proof.
  intros L M T R Bounds Local Fit Loc Alloc Cache WF Bound.
  cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [Gg EWF]; apply Nat.ltb_lt in Gg.
  pose proof (@fit_physical_expression G c l d F budget e 0 L M T R Bounds Local Fit Loc Alloc Cache EWF Bound) as Expr.
  cbn [AguaL.step]; destruct (AguaL.evalE e l) as [value|err] eqn:Run; cbn [AguaL.bind].
  - split; [reflexivity|]. change (Triple (compileE (exprContext c) e 0++[movMR (slot R15 (tGlobal (tab c) g)) RAX])
      (fun u=>u=d) (fun u=>MemRel G (AguaL.setGlobal (AguaL.heap l) g value) (dmem u) /\ SPost G F d u)).
    eapply triple_bind; [exact Expr|]. intros mid [Value [M' [Post Eval]]].
    eapply triple_weaken with (Q:=fun u=>MemRel G (AguaL.setGlobal (AguaL.heap l) g value) (dmem u) /\ SPost G F mid u).
    + intros u Eq; exact Eq.
    + intros u [M'' Post']; split; [exact M''|eapply spost_trans; eauto].
    + apply physical_global_write; [exact L|exact M'|exact T|rewrite (sp_table Post); exact R|exact Gg|exact (value_rax Value)].
  - destruct Expr as [Error Exit]; split; [exact Error|apply branch_taken_suffix,Exit].
Qed.
Print Assumptions physical_gset_refines.
End AguaLPhysicalGlobalCommand.
