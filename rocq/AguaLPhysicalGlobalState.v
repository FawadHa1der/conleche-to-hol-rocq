(** Full GSet continuation-state restoration: exact physical heap, allocated
    and stack locals, tier cache, forward bounds facts, and caller memory. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64BranchHoare X64JumpHoare
  AguaL AguaLTemps AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext AguaLCompileStmt AguaLGenContract AguaLTier
  AguaLLocalState AguaLAllocationFacts AguaLTable AguaLCompilerWF AguaLEvaluationState AguaLFlowState AguaLBce AguaLBcePost
  AguaLStateContext AguaLCompilerState AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalRelative
  AguaLTemporaryFit AguaLPhysicalStackFit AguaLPhysicalExpressionFit AguaLPhysicalGlobalWriteState AguaLStatementPost.
Import ListNotations X64Words X64 X64Hoare X64Frames X64BranchHoare X64JumpHoare
  AguaLTemps AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext AguaLCompileStmt AguaLGenContract AguaLTier
  AguaLLocalState AguaLAllocationFacts AguaLTable AguaLCompilerWF AguaLEvaluationState AguaLFlowState AguaLBce AguaLBcePost
  AguaLStateContext AguaLCompilerState AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalRelative
  AguaLTemporaryFit AguaLPhysicalStackFit AguaLPhysicalExpressionFit AguaLPhysicalGlobalWriteState AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalGlobalState.
Lemma spost_frame_bounds G F d u : FrameBounds G d F -> SPost G F d u -> FrameBounds G u F.
Proof. intros Bounds Post; unfold FrameBounds,frameTop in *; now rewrite (sp_stack Post). Qed.
Theorem physical_gset_state G c path p fuel l d F budget g e : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  LocalsFit c -> TmpFit (localsCount c) F 0 budget -> SlotFit c F ->
  LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d -> FlowState c l ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.GSet g e)=true -> (tempsE e<=budget)%nat ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.GSet g e) l with
  | AguaL.Ok (signal,last)=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.GSet g e)) (fun u=>u=d)
      (fun u=>MemRel G (AguaL.heap last) (dmem u) /\ SPost G F d u /\
        CompilerState (withFacts c (postF (boundsFacts c) (AguaL.GSet g e))) (layoutTable G)
          (AguaLPhysicalTableState.AguaLPhysicalTableState.layoutWorld G) last u budget)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\
      BranchTriple (compileS c path (AguaL.GSet g e)) "ca_error"%string true (fun u=>u=d)
        (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ GPost G (frameTop d F) d u)
  end.
Proof.
  intros L M T R Bounds Local Fit Slots Loc Alloc Cache Flow WF Bound.
  cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [Gg EWF]; apply Nat.ltb_lt in Gg.
  pose proof (@fit_physical_expression G c l d F budget e 0 L M T R Bounds Local Fit Loc Alloc Cache EWF Bound) as Expr.
  cbn [AguaL.step]; destruct (AguaL.evalE e l) as [value|err] eqn:Run; cbn [AguaL.bind].
  - split; [reflexivity|]. cbn [compileS]. eapply triple_bind; [exact Expr|].
    intros mid [Value [M' [Post Eval]]].
    eapply triple_weaken with (Q:=fun u=>MemRel G (AguaL.setGlobal (AguaL.heap l) g value) (dmem u) /\
      SPost G F mid u /\ LocalsAt c l u /\ CachedTier (exprContext c) l u).
    + intros u Eq; exact Eq.
    + intros u [M'' [Post' [Loc' Cache']]]. pose proof (@spost_trans G F d mid u Post Post') as Total.
      split; [exact M''|split; [exact Total|]]. constructor.
      * apply state_withFacts; eapply fit_stack_state; [exact L|exact M''|exact T|rewrite (sp_table Total); exact R|
          eapply spost_frame_bounds; eauto|exact Local|exact Fit|exact Slots|exact Loc'|exact Alloc|exact Cache'].
      * apply physical_relative_table; [exact L|rewrite (sp_table Total); exact R].
      * eapply flow_post with (p:=p) (fuel:=fuel); [exact Flow|]. cbn [AguaL.step]; rewrite Run; reflexivity.
    + apply physical_global_write_state; [exact L|exact M'|exact T|rewrite (sp_table Post); exact R|exact Gg|
        eapply spost_frame_bounds; eauto|exact Slots|exact Alloc|exact (evaluation_locals Eval)|exact (evaluation_cache Eval)|exact (value_rax Value)].
  - destruct Expr as [Error Exit]; split; [exact Error|apply branch_taken_suffix,Exit].
Qed.
Print Assumptions physical_gset_state.
End AguaLPhysicalGlobalState.
