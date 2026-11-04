(** Every exact assignment selector retains its failure register and memory
    frame, before any source local is committed. Generated destinations may
    be clobbered, and the frame records that rather than assuming rollback. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Frames X64RegFrame X64FrameExit X64FullExit X64RegisterExit AguaL AguaLOperands
  AguaLCompileExpr AguaLExprContract AguaLExprErrorFrames AguaLBoundsOnly AguaLGenErrorContract AguaLCompileContext
  AguaLCompileStores AguaLCompileStmt AguaLLocalTarget AguaLAssignmentCommand AguaLPlainSet AguaLCachedSet AguaLSetSelectors
  AguaLGenSetFrames AguaLGenSet AguaLTierIndex.
Import ListNotations X64 X64Frames X64RegFrame X64FrameExit X64FullExit X64RegisterExit AguaLOperands
  AguaLCompileExpr AguaLExprContract AguaLExprErrorFrames AguaLBoundsOnly AguaLGenErrorContract AguaLCompileContext
  AguaLCompileStores AguaLCompileStmt AguaLLocalTarget AguaLAssignmentCommand AguaLPlainSet AguaLCachedSet AguaLSetSelectors
  AguaLGenSetFrames AguaLGenSet AguaLTierIndex.
Set Implicit Arguments.
Module AguaLAssignmentErrorFrames.
Definition assignRegs c x := regUnion (assignmentRegisters c x) (localRegisters c x).
Lemma plainSet_error_frame c w l d x e err budget : AguaL.evalE e l=AguaL.Error err ->
  Pre (exprContext c) w l d e 0 budget -> FrameExits (plainSet c x e) "ca_error"%string (footprint (exprContext c) d e 0) d.
Proof. intros Eval P; unfold plainSet; apply frame_exits_suffix; eapply compileE_error_frame; [exact Eval|exact P]. Qed.
Lemma cachedSet_error_frame c w l d x e err budget : AguaL.evalE e l=AguaL.Error err ->
  Pre (exprContext c) w l d e 0 budget -> FrameExits (cachedSet c x e) "ca_error"%string (footprint (exprContext c) d e 0) d.
Proof. intros Eval P; unfold cachedSet; apply frame_exits_suffix; eapply compileE_error_frame; [exact Eval|exact P]. Qed.
Lemma assignment_scratch c x r : scratch r -> assignRegs c x r.
Proof. intros R; left; right; left; exact R. Qed.
Theorem compile_assign_error_frame c w l d path x e err budget p run : AguaL.step p run (AguaL.Assign x e) l=AguaL.Error err ->
  AssignmentPre c w l d x e budget -> Analysis (genContext c) l ->
  err=AguaL.OutOfBounds /\ FullExits (compileS c path (AguaL.Assign x e)) "ca_error"%string
    (assignRegs c x) (footprint (exprContext c) d e 0) d.
Proof.
  intros Error [Expr SetP] Analysis; cbn [AguaL.step] in Error; destruct (AguaL.evalE e l) as [v|ee] eqn:Eval; [discriminate|].
  inversion Error; subst err; split; [eapply evalE_error_is_bounds; exact Eval|].
  change (FullExits (compileSet c x e) "ca_error"%string (assignRegs c x) (footprint (exprContext c) d e 0) d).
  destruct (cachedVariable c x) eqn:Cached.
  - unfold compileSet; rewrite Cached; apply full_exits_memory; [apply assignment_scratch|eapply cachedSet_error_frame; eauto].
  - rewrite (@compileSet_uncached c x e Cached); destruct (genSet c x e) as [code|] eqn:Gen.
    + apply full_exits_register; eapply reg_exits_weaken with (A:=regUnion (fun r=>In r (pool c)) (localRegisters c x)).
      * intros r [R|R]; [left; left; exact R|right; exact R].
      * eapply genSet_error_frame; [exact Gen|exact Eval|exact SetP|exact Analysis].
    + destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc.
      * destruct (loadInto (leafContext (exprContext c)) r e) as [code|] eqn:Load.
        -- exfalso; eapply AguaLErrorFacts.AguaLErrorFacts.simple_no_error; [eapply loadInto_simple; exact Load|exact Eval].
        -- apply full_exits_memory; [apply assignment_scratch|eapply plainSet_error_frame; eauto].
      * apply full_exits_memory; [apply assignment_scratch|eapply plainSet_error_frame; eauto].
Qed.
Print Assumptions compile_assign_error_frame.
End AguaLAssignmentErrorFrames.
