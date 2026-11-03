(** Assignment preserves the finite source-local representation and refreshes
    or preserves the tier cache as appropriate. Allocation and stack bounds
    are ordinary finite layout facts, not execution assumptions. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64 X64Hoare X64Frames X64RegFrame X64FullFrame AguaL AguaLTier AguaLExprContract
  AguaLCompileExpr AguaLCompileContext AguaLCompileStmt AguaLCommandRegisters AguaLLocalTarget AguaLLocalUpdate
  AguaLGenSet AguaLPlainSet AguaLCachedSet AguaLCachedSetMask AguaLAssignmentCommand AguaLAllocationFacts AguaLLocalState.
Import ListNotations X64 X64Hoare X64Frames X64RegFrame X64FullFrame AguaLTier AguaLExprContract
  AguaLCompileExpr AguaLCompileContext AguaLCompileStmt AguaLCommandRegisters AguaLLocalTarget AguaLLocalUpdate
  AguaLGenSet AguaLPlainSet AguaLCachedSet AguaLCachedSetMask AguaLAssignmentCommand AguaLAllocationFacts AguaLLocalState.
Set Implicit Arguments.
Module AguaLAssignmentState.
Lemma cached_variable_eq c x : cachedVariable c x=true -> tierVariable c=Some x.
Proof.
  unfold cachedVariable; destruct (tierVariable c) as [y|] eqn:Tier; [|discriminate].
  intro Eq; apply Nat.eqb_eq in Eq; subst y; reflexivity.
Qed.
Lemma allocation_tier_free c x : AllocationGood c -> tierVariable c<>None -> ~localRegisters c x RSI.
Proof.
  intros Good Tier; unfold localRegisters; destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc; [|tauto].
  unfold oneReg; intro Eq; subst r; destruct (@allocation_reserved c Good x RSI Alloc) as [_ [_ [_ Free]]].
  apply (Free Tier); reflexivity.
Qed.
Lemma assignment_uncached_cache c l d t x e v : AllocationGood c -> cachedVariable c x=false ->
  CachedTier (exprContext c) l d -> AssignmentResult c x e d v t -> CachedTier (exprContext c) (AguaL.setLoc l x v) t.
Proof.
  intros Good NotCached Cache Update y Tier; change (tierVariable c=Some y) in Tier.
  assert (Different : Nat.eqb y x=false) by (unfold cachedVariable in NotCached; rewrite Tier in NotCached; exact NotCached).
  cbn [AguaL.setLoc AguaL.locals]; rewrite Different.
  rewrite (full_regs (local_update_frame Update) RSI).
  - apply Cache; exact Tier.
  - intros [[Pool|[Scratch|[Cached Eq]]]|Local].
    + exact (@pool_cached c y Tier Pool).
    + unfold scratch in Scratch; intuition discriminate.
    + congruence.
    + apply (@allocation_tier_free c x Good ltac:(congruence)),Local.
Qed.
Lemma assignment_cached_cache c l t x v : cachedVariable c x=true -> regs t RSI=tierBit v ->
  CachedTier (exprContext c) (AguaL.setLoc l x v) t.
Proof.
  intros Cached Mask y Tier; change (tierVariable c=Some y) in Tier; pose proof (@cached_variable_eq c x Cached) as Eq.
  assert (y=x) by congruence; subst y; cbn [AguaL.setLoc AguaL.locals]; rewrite Nat.eqb_refl; exact Mask.
Qed.
Theorem compile_assign_state c w l d path x e v budget : AguaL.evalE e l=AguaL.Ok v ->
  AssignmentPre c w l d x e budget -> AllocationGood c -> LocalsAt c l d -> (x<localsCount c)%nat ->
  Triple (compileS c path (AguaL.Assign x e)) (fun t=>t=d)
    (fun t=>AssignmentResult c x e d v t /\ LocalsAt c (AguaL.setLoc l x v) t /\ CachedTier (exprContext c) (AguaL.setLoc l x v) t).
Proof.
  intros Eval P Good Locals X; destruct (cachedVariable c x) eqn:Cached.
  - destruct P as [Expr SetP]; change (Triple (compileSet c x e) (fun t=>t=d)
      (fun t=>AssignmentResult c x e d v t /\ LocalsAt c (AguaL.setLoc l x v) t /\ CachedTier (exprContext c) (AguaL.setLoc l x v) t)).
    unfold compileSet; rewrite Cached; pose proof (@cached_variable_eq c x Cached) as Tier.
    eapply triple_weaken; [intros t Eq; exact Eq| |eapply cachedSet_mask_correct;
      [exact Eval|exact Expr|exact (set_owned SetP)|apply allocation_tier_free; [exact Good|congruence]]].
    intros t [Update Mask]; assert (Result : AssignmentResult c x e d v t).
    { eapply local_update_weaken with (A:=cacheRegisters); [|intros q Q; exact Q|exact Update].
      intros r [R|R]; right; [left; exact R|right; split; [exact Cached|exact R]]. }
    split; [exact Result|split].
    + eapply locals_after_assignment; [exact Good|exact Locals|exact X| |exact Result].
      pose proof (pre_fit Expr); pose proof (pre_bound Expr).
      change (8*Z.of_nat (localsCount c+budget)<=X64Words.X64Words.wordModulus)%Z in H; lia.
    + eapply assignment_cached_cache; [exact Cached|exact Mask].
  - eapply triple_weaken; [intros t Eq; exact Eq| |eapply compile_assign_locals;
      [exact Eval|exact P|exact Good|exact Locals|exact X]].
    intros t [Result NewLocals]; split; [exact Result|split; [exact NewLocals|]].
    eapply assignment_uncached_cache; [exact Good|exact Cached|exact (pre_cached (proj1 P))|exact Result].
Qed.
Print Assumptions compile_assign_state.
End AguaLAssignmentState.
