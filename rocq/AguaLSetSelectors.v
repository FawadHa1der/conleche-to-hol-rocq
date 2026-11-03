(** Exact assignment selector relations. The older setInPlace fallback is
    subsumed by genInPlace, and an immediate stack store is already selected
    by genSet; these dead fallback branches are removed by proof. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64 X64Parse X64CompilerBin AguaL AguaLOperands AguaLCompilerDirect AguaLGenPrimitive
  AguaLCompileExpr AguaLCompileContext AguaLCompileStores AguaLCompileStmt.
Import ListNotations X64 X64Parse X64CompilerBin AguaLOperands AguaLCompilerDirect AguaLGenPrimitive
  AguaLCompileExpr AguaLCompileContext AguaLCompileStores AguaLCompileStmt.
Set Implicit Arguments.
Module AguaLSetSelectors.
Theorem setInPlace_subsumed c x e instr : setInPlace c x e=Some instr -> genInPlace c x e=Some [instr].
Proof.
  destruct e; cbn [setInPlace]; intro Code; try discriminate.
  destruct e1; try discriminate; destruct e2; try discriminate.
  destruct (Nat.eqb n x && fitsImm32 w) eqn:Tests; [|discriminate].
  apply andb_true_iff in Tests; destruct Tests as [Equal Fits]; apply Nat.eqb_eq in Equal; subst n.
  unfold genInPlace; rewrite Nat.eqb_refl; cbn [negb].
  destruct b; cbn [aluDirect] in Code; try discriminate; inversion Code; subst instr;
    destruct (lookupAlloc x (allocation c)); cbn [simpleOp]; rewrite Fits; reflexivity.
Qed.
Lemma genSet_none_inplace c x e : genSet c x e=None -> genInPlace c x e=None.
Proof. unfold genSet; destruct (genInPlace c x e); [discriminate|reflexivity]. Qed.
Lemma genSet_none_old c x e : genSet c x e=None -> setInPlace c x e=None.
Proof.
  intros None; destruct (setInPlace c x e) as [instr|] eqn:Old; [|reflexivity].
  pose proof (@setInPlace_subsumed c x e instr Old); pose proof (@genSet_none_inplace c x e None); congruence.
Qed.
Lemma genSet_none_stack_imm c x e z : genSet c x e=None -> lookupAlloc x (allocation c)=None ->
  simpleOp (leafContext (exprContext c)) e=Some (Imm z) -> False.
Proof.
  intros None Alloc Simple; unfold genSet in None; destruct (genInPlace c x e); [discriminate|].
  rewrite Alloc,Simple in None; discriminate.
Qed.
Definition plainSet c x e := compileE (exprContext c) e 0++[storeRax c x].
Lemma compileSet_uncached c x e : cachedVariable c x=false -> compileSet c x e=
  match genSet c x e with Some code=>code|None=>match lookupAlloc x (allocation c) with
    | Some r=>match loadInto (leafContext (exprContext c)) r e with Some code=>code|None=>plainSet c x e end
    | None=>plainSet c x e end end.
Proof.
  intro Cached; unfold compileSet; rewrite Cached; destruct (genSet c x e) as [code|] eqn:Gen; [reflexivity|].
  rewrite (@genSet_none_old c x e Gen); unfold plainSet,storeRax; destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc.
  - destruct (loadInto (leafContext (exprContext c)) r e); reflexivity.
  - destruct (simpleOp (leafContext (exprContext c)) e) as [[[r|a]|z]|] eqn:Simple; try reflexivity.
    exfalso; eapply genSet_none_stack_imm; eauto.
Qed.
Print Assumptions compileSet_uncached.
End AguaLSetSelectors.
