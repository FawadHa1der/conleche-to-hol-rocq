(** Actual cached-tier entry instructions. The cache is related to the
    future initialized parameter state, while current arbitrary locals and
    every other incoming register are preserved. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame
  AguaL AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLTier AguaLGenTierLength
  AguaLCompileContext AguaLLocalTarget AguaLLocalUpdate AguaLLocalState AguaLAllocationFacts AguaLFunctionEntry.
Import ListNotations X64Words X64 X64Hoare X64RegFrame AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLGenObserve
  AguaLGenContract AguaLTier AguaLGenTierLength AguaLCompileContext AguaLLocalTarget AguaLLocalUpdate AguaLLocalState AguaLAllocationFacts AguaLFunctionEntry.
Set Implicit Arguments.
Module AguaLTierEntry.
Theorem tierEntry_value c x d : tierVariable c=Some x ->
  Triple (tierEntry c) (fun t=>t=d)
    (fun t=>RegValue (oneReg RSI) d t RSI (tierBit (regs d (nth x argRegs RDI)))).
Proof.
  intro Tier; unfold tierEntry; rewrite Tier.
  change (Triple ([movRR RSI (nth x argRegs RDI)]++tierDesc RSI) (fun t=>t=d)
    (fun t=>RegValue (oneReg RSI) d t RSI (tierBit (regs d (nth x argRegs RDI))))).
  eapply triple_bind with (Q:=fun t=>t=setReg d RSI (regs d (nth x argRegs RDI))).
  - eapply triple_weaken with (P:=fun t=>setReg t RSI (regs t (nth x argRegs RDI))=setReg d RSI (regs d (nth x argRegs RDI)))
      (Q:=fun t=>t=setReg d RSI (regs d (nth x argRegs RDI)));
      [intros t ->; reflexivity|intros t E; exact E|exact (@triple_movRR RSI (nth x argRegs RDI) (fun t=>t=setReg d RSI (regs d (nth x argRegs RDI))))].
  - intros mid ->; eapply triple_weaken; [intros t E; exact E| |apply tier_mask_correct].
    intros t V; constructor.
    + eapply frame_continue; [apply rf_reg|exact (rv_frame V)|auto].
    + rewrite (rv_value V); cbn [regs setReg]; rewrite putReg_same; reflexivity.
Qed.
Theorem tierEntry_cache c future d :
  (forall x,tierVariable c=Some x -> regs d (nth x argRegs RDI)=AguaL.locals future x) ->
  Triple (tierEntry c) (fun t=>t=d)
    (fun t=>RegFrame (oneReg RSI) d t /\ CachedTier (exprContext c) future t).
Proof.
  intro Incoming; destruct (tierVariable c) as [x|] eqn:Tier.
  - eapply triple_weaken; [intros t E; exact E| |apply tierEntry_value; exact Tier].
    intros t V; split; [exact (rv_frame V)|]. intros y Y.
    change (tierVariable c=Some y) in Y; rewrite Tier in Y; inversion Y; subst y.
    rewrite (rv_value V),(Incoming x eq_refl); reflexivity.
  - unfold tierEntry; rewrite Tier; eapply triple_weaken with (Q:=fun t=>t=d); [intros t E; exact E| |apply triple_nil].
    intros t ->; split; [apply rf_refl|intros x X; change (tierVariable c=Some x) in X; rewrite Tier in X; discriminate].
Qed.
Lemma locals_tier_frame c l d t : AllocationGood c -> tierVariable c<>None ->
  LocalsAt c l d -> RegFrame (oneReg RSI) d t -> LocalsAt c l t.
Proof.
  intros Good Has Locals F x X; eapply localValue_regFrame; [exact F| |apply Locals; exact X].
  unfold localRM; destruct (lookupAlloc x (allocation c)) as [r|] eqn:E.
  - cbn [OperandFree]; unfold oneReg; exact (proj2 (proj2 (proj2 (@allocation_reserved c Good x r E))) Has).
  - cbn [OperandFree AddressFree localSlot slot base index]; split; [unfold oneReg; discriminate|exact I].
Qed.
Print Assumptions tierEntry_cache.
End AguaLTierEntry.
