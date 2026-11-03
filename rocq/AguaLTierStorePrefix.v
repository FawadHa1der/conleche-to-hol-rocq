(** Tiered command operands are simple by upstream Stmt.wf. The actual
    loadTier/tierDesc prefix preserves the already evaluated index/value. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaL AguaLOperands AguaLLeafObservation
  AguaLTemps AguaLCompileExpr AguaLCompilerObserved AguaLScalar AguaLTier AguaLTierIndex
  AguaLGenContract AguaLGenTierLength AguaLGenStoreValue AguaLCompileContext AguaLCompileStmt.
Import ListNotations X64Words X64 X64Hoare X64RegFrame AguaLOperands AguaLLeafObservation
  AguaLTemps AguaLCompileExpr AguaLCompilerObserved AguaLScalar AguaLTier AguaLTierIndex
  AguaLGenContract AguaLGenTierLength AguaLGenStoreValue AguaLCompileContext AguaLCompileStmt.
Set Implicit Arguments.
Module AguaLTierStorePrefix.
Theorem loadTier_correct c e d u : isSimple e=true -> Ready (leafContext (exprContext c)) e d u ->
  Triple (loadTier c e) (fun t=>t=d) (fun t=>RegValue (oneReg RCX) d t RCX u).
Proof.
  intros Simple Ready; unfold loadTier; destruct (loadInto (leafContext (exprContext c)) RCX e) as [code|] eqn:Load.
  - eapply triple_weaken with (Q:=fun t=>t=setReg d RCX u);
      [intros t Eq; exact Eq|intros t Eq; subst t; apply rv_reg|eapply loadInto_ready_correct; [exact Load|exact Ready]].
  - pose proof (@AguaLTierIndex.loadInto_complex (leafContext (exprContext c)) RCX e Load); congruence.
Qed.
Theorem loadTier_mask_correct c e d u : isSimple e=true -> Ready (leafContext (exprContext c)) e d u ->
  Triple (loadTier c e++tierDesc RCX) (fun t=>t=d) (fun t=>RegValue (oneReg RCX) d t RCX (tierBit u)).
Proof.
  intros Simple Ready; eapply triple_bind; [exact (@loadTier_correct c e d u Simple Ready)|].
  intros mid V; eapply triple_weaken; [intros t Eq; exact Eq| |apply tier_mask_correct].
  intros out Mask; constructor.
  - eapply frame_continue; [exact (rv_frame V)|exact (rv_frame Mask)|auto].
  - rewrite (rv_value Mask),(rv_value V); reflexivity.
Qed.
Lemma pool_cached_tier_free c w l d e fr tier : PoolPre c w l d e fr ->
  isT (exprContext c) tier=true -> ~In RSI fr.
Proof.
  intros P T; destruct tier; cbn [isT] in T; try discriminate.
  cbn [exprContext tierLocal] in T.
  destruct (tierVariable c) as [x|] eqn:X; [exact (pool_tier P X)|discriminate].
Qed.
Print Assumptions loadTier_mask_correct.
End AguaLTierStorePrefix.
