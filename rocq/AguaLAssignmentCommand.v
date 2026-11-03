(** Full Assign instruction lowering: cached tier, genSet/genInPlace,
    simple allocated values, and compileE fallback. Postconditions expose
    the written local and the exact permitted register/memory footprint. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Hoare X64Frames X64RegFrame X64ExitHoare AguaL AguaLOperands AguaLCompileExpr
  AguaLExprContract AguaLExprBinary AguaLTierIndex AguaLBoundsOnly AguaLGenPrimitive AguaLGenErrorContract
  AguaLCompileContext AguaLCompileStores AguaLCompileStmt AguaLLocalTarget AguaLLocalUpdate AguaLGenSet AguaLSetSelectors AguaLPlainSet AguaLCachedSet.
Import ListNotations X64 X64Hoare X64Frames X64RegFrame X64ExitHoare AguaLOperands AguaLCompileExpr
  AguaLExprBinary AguaLTierIndex AguaLBoundsOnly AguaLGenPrimitive AguaLGenErrorContract
  AguaLCompileContext AguaLCompileStores AguaLCompileStmt AguaLLocalTarget AguaLLocalUpdate AguaLGenSet AguaLSetSelectors AguaLPlainSet AguaLCachedSet.
Set Implicit Arguments.
Module AguaLAssignmentCommand.
Definition AssignmentPre c w l d x e budget := AguaLExprContract.Pre (exprContext c) w l d e 0 budget /\ SetPre c w l d x e.
Definition assignmentRegisters c x := regUnion (fun r=>In r (pool c))
  (regUnion scratch (fun r=>cachedVariable c x=true /\ oneReg RSI r)).
Definition AssignmentResult c x e d v t := LocalUpdateResult (assignmentRegisters c x) (AguaLExprContract.footprint (exprContext c) d e 0) c x d v t.
Theorem compile_assign_correct c w l d path x e v budget : AguaL.evalE e l=AguaL.Ok v -> AssignmentPre c w l d x e budget ->
  Triple (compileS c path (AguaL.Assign x e)) (fun t=>t=d) (fun t=>AssignmentResult c x e d v t).
Proof.
  intros Eval [Expr SetP]; change (Triple (compileSet c x e) (fun t=>t=d) (fun t=>AssignmentResult c x e d v t)).
  destruct (cachedVariable c x) eqn:Cached.
  - unfold compileSet; rewrite Cached.
    eapply triple_weaken; [intros t Eq; exact Eq| |exact (@cachedSet_correct c w l d x e v budget Eval Expr (set_owned SetP))].
    intros t Update; eapply local_update_weaken with (A:=cacheRegisters); [|intros q Q; exact Q|exact Update].
    intros r [R|R]; right; [left; exact R|right; split; [exact Cached|exact R]].
  - rewrite (@compileSet_uncached c x e Cached); destruct (genSet c x e) as [code|] eqn:Gen.
    + eapply triple_weaken; [intros t Eq; exact Eq| |eapply genSet_correct; [exact Gen|exact Eval|exact SetP]].
      intros t Update; eapply local_update_weaken with (A:=fun r=>In r (pool c)) (B:=fun _=>False);
        [intros r R; left; exact R|intros q Impossible; contradiction|exact Update].
    + assert (Plain : Triple (plainSet c x e) (fun t=>t=d) (fun t=>AssignmentResult c x e d v t)).
      { eapply triple_weaken; [intros t Eq; exact Eq| |exact (@plainSet_correct c w l d x e v budget Eval Expr (set_owned SetP))].
        intros t Update; eapply local_update_weaken; [intros r R; right; left; exact R|intros q Q; exact Q|exact Update]. }
      destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc; [|exact Plain].
      destruct (loadInto (leafContext (exprContext c)) r e) as [code|] eqn:Load; [|exact Plain].
      eapply triple_weaken; [intros t Eq; exact Eq| |eapply loadInto_reg_correct;
        [exact Load|eapply facts_simple; [exact (AguaLExprContract.pre_facts Expr)|eapply loadInto_simple; exact Load|exact Eval]]].
      intros t V; apply local_store_update; apply local_register_result with (r:=r); [exact Alloc|exact V].
Qed.
Theorem compile_assign_error c w l d path x e err budget p run : AguaL.step p run (AguaL.Assign x e) l=AguaL.Error err ->
  AssignmentPre c w l d x e budget -> Analysis (genContext c) l ->
  err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Assign x e)) "ca_error"%string (fun t=>t=d).
Proof.
  intros Error [Expr SetP] Analysis; cbn [AguaL.step] in Error; destruct (AguaL.evalE e l) as [v|ee] eqn:Eval; [discriminate|].
  inversion Error; subst err; split; [eapply evalE_error_is_bounds; exact Eval|].
  change (Exits (compileSet c x e) "ca_error"%string (fun t=>t=d)); destruct (cachedVariable c x) eqn:Cached.
  - unfold compileSet; rewrite Cached; eapply cachedSet_error; [exact Eval|exact Expr].
  - rewrite (@compileSet_uncached c x e Cached); destruct (genSet c x e) as [code|] eqn:Gen.
    + eapply genSet_error; [exact Gen|exact Eval|exact SetP|exact Analysis].
    + destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc; [|eapply plainSet_error; [exact Eval|exact Expr]].
      destruct (loadInto (leafContext (exprContext c)) r e) as [code|] eqn:Load.
      * exfalso; eapply AguaLErrorFacts.AguaLErrorFacts.simple_no_error; [eapply loadInto_simple; exact Load|exact Eval].
      * eapply plainSet_error; [exact Eval|exact Expr].
Qed.
Print Assumptions compile_assign_correct.
Print Assumptions compile_assign_error.
End AguaLAssignmentCommand.
