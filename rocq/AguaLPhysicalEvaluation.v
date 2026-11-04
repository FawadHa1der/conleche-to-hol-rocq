(** Concrete compileE from the upstream physical memory/frame representation.
    Successful paths preserve the full memory relation and protected caller
    memory. Bounds failures use the already-proved actual ca_error exit;
    its stronger GPost contract remains a separate obligation. *)
From Stdlib Require Import Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64Ownership X64ExitHoare
  AguaL AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLExprContract AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLCompilerWF AguaLEvaluationState AguaLWFEvaluation AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalFrame AguaLPhysicalStackState AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost.
Import X64Words X64 X64Hoare X64Frames X64Ownership X64ExitHoare
  AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLExprContract AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLCompilerWF AguaLEvaluationState AguaLWFEvaluation AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalFrame AguaLPhysicalStackState AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalEvaluation.
Lemma expression_spost G c d u F e k : LayoutOk G -> FrameBounds G d F -> (localsCount c+k+tempsE e<=F)%nat ->
  Frame (footprint (exprContext c) d e k) d u -> Keeps d u -> SPost G F d u.
Proof.
  intros L B Fit Fm K; constructor.
  - exact (frame_rsp Fm).
  - apply (frame_regs Fm); unfold scratch; intuition discriminate.
  - exact (frame_r15 Fm).
  - rewrite (frame_regs Fm (r:=R14)) by (unfold scratch; intuition discriminate); lia.
  - eapply pres_of_memory_frame; [exact K|exact Fm|].
    unfold footprint; change (forall q,tempRegion (regs d RSP) (localsCount c) k (tempsE e) q -> WritableAddress G (frameTop d F) q).
    apply temporary_writable; assumption.
Qed.
Theorem physical_evaluation G c l d F budget e k : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  (localsCount c+budget<=F)%nat -> LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d ->
  exprWF (localsCount c) (layoutTable G) e=true -> (k+tempsE e<=budget)%nat ->
  match AguaL.evalE e l with
  | AguaL.Ok value=>Triple (compileE (exprContext c) e k) (fun u=>u=d)
      (fun u=>ValueFrame (footprint (exprContext c) d e k) d u value /\ MemRel G (AguaL.heap l) (dmem u) /\ SPost G F d u /\
        EvaluationState c (layoutTable G) (layoutWorld G) l u budget)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileE (exprContext c) e k) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros L M T R B Fit Loc Alloc Cache WF Bound.
  pose proof (@physical_evaluation_state G c l d F budget L M T R B Fit Loc Alloc Cache) as State.
  pose proof (@well_formed_evaluation c (layoutTable G) (layoutWorld G) l d budget e k State WF Bound) as Eval.
  destruct (AguaL.evalE e l) as [value|err]; [|exact Eval].
  eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Eval)].
  intros u [[Value State'] Keep]; split; [exact Value|split; [|split; [|exact State']]].
  - eapply physical_memory_frame; [exact L|exact M| |exact (value_frame Value)|exact Keep].
    unfold footprint; eapply temporary_stack_addresses; [exact L|exact B|change (localsCount c+k+tempsE e<=F)%nat; lia].
  - eapply (@expression_spost G c d u F e k); [exact L|exact B|lia|exact (value_frame Value)|exact Keep].
Qed.
Print Assumptions physical_evaluation.
End AguaLPhysicalEvaluation.
