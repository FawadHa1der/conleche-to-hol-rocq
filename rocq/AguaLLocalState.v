(** Finite source-local representation after actual assignment. All unchanged
    locals are proved preserved from injective register allocation and
    disjoint stack slots, including fixed-width address wrap bounds. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLTemps AguaLExprContract
  AguaLCompileContext AguaLLocalTarget AguaLLocalUpdate AguaLAssignmentCommand AguaLAllocationFacts.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLTemps AguaLExprContract
  AguaLCompileContext AguaLLocalTarget AguaLLocalUpdate AguaLAssignmentCommand AguaLAllocationFacts.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLLocalState.
Definition LocalsAt c l d := forall x,(x<localsCount c)%nat -> localValue c x d (AguaL.locals l x).
Lemma local_slot_offset d x : addr d (localSlot x)=offset (regs d RSP) (8*x).
Proof.
  unfold localSlot,slot,addr,offset; cbn [base index displacement]; rewrite Z.add_0_r,Nat2Z.inj_mul; reflexivity.
Qed.
Lemma assignment_local_disjoint c d x y e : (x<localsCount c)%nat -> (y<localsCount c)%nat -> x<>y ->
  8*Z.of_nat (localsCount c+tempsE e)<=wordModulus ->
  forall j,(j<8)%nat -> ~union (footprint (exprContext c) d e 0) (localRegion c x d) (offset (addr d (localSlot y)) j).
Proof.
  intros X Y Neq Fit j J [Temp|Target].
  - rewrite local_slot_offset in Temp; eapply (@local_temp_disjoint (regs d RSP) (localsCount c) 0 (tempsE e) y Y);
      [lia|exact J|exact Temp].
  - unfold localRegion in Target; destruct (lookupAlloc x (allocation c)); [contradiction|].
    destruct Target as [i [I Eq]]; rewrite !local_slot_offset in Eq.
    eapply (@array_words_disjoint (regs d RSP) x y); [rewrite Nat2Z.inj_succ; lia|rewrite Nat2Z.inj_succ; lia|exact Neq|
      exact I|exact J|symmetry; exact Eq].
Qed.
Theorem locals_after_assignment c l d t x e v : AllocationGood c -> LocalsAt c l d ->
  (x<localsCount c)%nat -> 8*Z.of_nat (localsCount c+tempsE e)<=wordModulus -> AssignmentResult c x e d v t ->
  LocalsAt c (AguaL.setLoc l x v) t.
Proof.
  intros Good Locals X Fit Update y Y; cbn [AguaL.setLoc AguaL.locals].
  destruct (Nat.eqb y x) eqn:Equal.
  - apply Nat.eqb_eq in Equal; subst y; exact (local_update_value Update).
  - apply Nat.eqb_neq in Equal; assert (Different : x<>y) by congruence.
    pose proof (local_update_frame Update) as F; specialize (Locals y Y).
    unfold localValue,localRM in Locals|-*; destruct (lookupAlloc y (allocation c)) as [r|] eqn:Alloc.
    + cbn [operandValue] in *; rewrite (full_regs F r); [exact Locals|].
      intros [Free|Target]; [eapply allocated_assignment_free; [exact Good|exact Alloc|exact Free]|
        eapply distinct_local_register_free; [exact Good|exact Different|exact Alloc|exact Target]].
    + cbn [operandValue] in *.
      assert (SP : regs t RSP=regs d RSP).
      { apply (full_regs F); intros [Free|Target]; [exact (@assignment_stack_free c x Free)|exact (@local_stack_free c x Good Target)]. }
      assert (Addr : addr t (localSlot y)=addr d (localSlot y)).
      { rewrite !local_slot_offset,SP; reflexivity. }
      rewrite Addr; replace (load 8 (dmem t) (addr d (localSlot y))) with (load 8 (dmem d) (addr d (localSlot y))); [exact Locals|].
      symmetry; apply load_ext; intros j J; apply (full_memory F).
      eapply assignment_local_disjoint; [exact X|exact Y|exact Different|exact Fit|exact J].
Qed.
Theorem compile_assign_locals c w l d path x e v budget : AguaL.evalE e l=AguaL.Ok v ->
  AssignmentPre c w l d x e budget -> AllocationGood c -> LocalsAt c l d -> (x<localsCount c)%nat ->
  Triple (AguaLCompileStmt.AguaLCompileStmt.compileS c path (AguaL.Assign x e)) (fun t=>t=d)
    (fun t=>AssignmentResult c x e d v t /\ LocalsAt c (AguaL.setLoc l x v) t).
Proof.
  intros Eval P Good Locals X; eapply triple_weaken; [intros t Eq; exact Eq| |eapply compile_assign_correct; [exact Eval|exact P]].
  intros t Update; split; [exact Update|]. eapply locals_after_assignment; [exact Good|exact Locals|exact X| |exact Update].
  destruct P as [Expr _]; pose proof (pre_fit Expr); pose proof (pre_bound Expr).
  change (8*Z.of_nat (localsCount c+budget)<=wordModulus) in H; lia.
Qed.
Print Assumptions compile_assign_locals.
End AguaLLocalState.
