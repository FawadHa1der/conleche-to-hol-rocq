(** Exact fallback tier-store suffix, with cached RSI or a simple tier loaded
    and masked in RCX. Index/value registers survive that tier prefix. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame X64FullFrame X64ExitHoare
  AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLTemps AguaLCompileExpr
  AguaLArrayMemory AguaLHeapView AguaLTier AguaLExprFacts AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLCompileStmt AguaLStoreSuffix AguaLByteCommand AguaLWordStorePrimitive AguaLTierStorePrefix.
Import ListNotations X64Words X64 X64Hoare X64RegFrame X64FullFrame X64ExitHoare
  AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLTemps AguaLCompileExpr
  AguaLArrayMemory AguaLHeapView AguaLTier AguaLExprFacts AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLCompileStmt AguaLStoreSuffix AguaLByteCommand AguaLWordStorePrimitive AguaLTierStorePrefix.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLTierStoreFallback.
Definition tierStoreBody c a r := storeCode (tdesc r (tWordLength (tab c) (AguaL.tier0 a)))
  (tdesc r (tWordBase (tab c) (AguaL.tier0 a))).
Definition tierStoreFallback c a tier := if isT (exprContext c) tier then tierStoreBody c a RSI
  else loadTier c tier++tierDesc RCX++tierStoreBody c a RCX.
Theorem tier_store_body_correct c w l a r d u j v :
  WordFacts (exprContext c) w l d (AguaL.tierA a u) -> TierLayout (exprContext c) a -> regs d r=tierBit u ->
  regs d RAX=j -> regs d RDX=v -> U j<Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))) ->
  Triple (tierStoreBody c a r) (fun t=>t=d)
    (fun t=>WordStoreResult (oneReg RCX) d (W (U (wordBase w (AguaL.tierA a u))+8*U j)) v t).
Proof.
  intros Words Layout Mask AX DX Bound.
  destruct (getZ_exists_bound (AguaL.words (AguaL.heap l) (AguaL.tierA a u)) (i:=U j)
    ltac:(pose proof (U_range j); lia)) as [old Old].
  change (Triple (checkedStore WordStore (tdesc r (wordsLength (exprContext c) (AguaL.tier0 a)))
    (tdesc r (wordsBase (exprContext c) (AguaL.tier0 a)))) (fun t=>t=d)
    (fun t=>WordStoreResult (oneReg RCX) d (W (U (wordBase w (AguaL.tierA a u))+8*U j)) v t)).
  eapply triple_weaken with (Q:=fun t=>StoreOutcome WordStore (wordBase w (AguaL.tierA a u)) d t);
    [intros t Eq; exact Eq| |eapply checkedStore_correct with (n:=Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))));
      [rewrite (@tdesc_word_length (exprContext c) a d r u Layout Mask); exact (wordLengthReads Words)|
       pose proof (wordLengthFits Words); unfold wordModulus in *; lia|rewrite AX; exact Bound|
       rewrite (@tdesc_word_base (exprContext c) a d r u Layout Mask); exact (wordBaseReads Words)|]].
  - intros t Store; constructor.
    + pose proof (stored_frame Store) as F; rewrite AX in F; exact F.
    + rewrite (stored_contents Store),AX,DX; reflexivity.
  - rewrite AX; eapply word_array_read; [exact (wordContents Words)|exact Old].
Qed.
Theorem tier_store_body_error c w l a r d u j :
  WordFacts (exprContext c) w l d (AguaL.tierA a u) -> TierLayout (exprContext c) a -> regs d r=tierBit u ->
  regs d RAX=j -> Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<=U j ->
  Exits (tierStoreBody c a r) "ca_error"%string (fun t=>t=d).
Proof.
  intros Words Layout Mask AX Bound; unfold tierStoreBody.
  change (Exits (checkedStore WordStore (tdesc r (wordsLength (exprContext c) (AguaL.tier0 a)))
    (tdesc r (wordsBase (exprContext c) (AguaL.tier0 a)))) "ca_error"%string (fun t=>t=d)).
  eapply checkedStore_error with (n:=Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))));
    [rewrite (@tdesc_word_length (exprContext c) a d r u Layout Mask); exact (wordLengthReads Words)|
     pose proof (wordLengthFits Words); unfold wordModulus in *; lia|rewrite AX; exact Bound].
Qed.
Theorem tier_store_fallback_correct c w l a tier d u j v :
  WordFacts (exprContext c) w l d (AguaL.tierA a u) -> TierLayout (exprContext c) a ->
  isSimple tier=true -> Ready (leafContext (exprContext c)) tier d u ->
  CachedTier (exprContext c) l d -> AguaL.evalE tier l=AguaL.Ok u ->
  regs d RAX=j -> regs d RDX=v -> U j<Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))) ->
  Triple (tierStoreFallback c a tier) (fun t=>t=d)
    (fun t=>WordStoreResult (oneReg RCX) d (W (U (wordBase w (AguaL.tierA a u))+8*U j)) v t).
Proof.
  intros Words Layout Simple Ready Cache ET AX DX Bound; unfold tierStoreFallback; destruct (isT (exprContext c) tier) eqn:Cached.
  - eapply tier_store_body_correct; [exact Words|exact Layout|eapply cachedTier_use; [exact Cache|exact Cached|exact ET]|exact AX|exact DX|exact Bound].
  - rewrite app_assoc; eapply triple_bind; [exact (@loadTier_mask_correct c tier d u Simple Ready)|].
    intros mid V; eapply triple_weaken with (Q:=fun t=>WordStoreResult (oneReg RCX) mid (W (U (wordBase w (AguaL.tierA a u))+8*U j)) v t);
      [intros t Eq; exact Eq| |eapply tier_store_body_correct;
        [|exact Layout|exact (rv_value V)| | |exact Bound]].
    + intros out Store; eapply word_store_weaken; [|eapply word_store_after_frame; [exact (rv_frame V)|exact Store]].
      intros q [Q|Q]; exact Q.
    + eapply wordFacts_regFrame; [exact (rv_frame V)|unfold oneReg; discriminate|exact Words].
    + rewrite (rf_regs (rv_frame V) RAX ltac:(unfold oneReg; discriminate)); exact AX.
    + rewrite (rf_regs (rv_frame V) RDX ltac:(unfold oneReg; discriminate)); exact DX.
Qed.
Theorem tier_store_fallback_error c w l a tier d u j :
  WordFacts (exprContext c) w l d (AguaL.tierA a u) -> TierLayout (exprContext c) a ->
  isSimple tier=true -> Ready (leafContext (exprContext c)) tier d u ->
  CachedTier (exprContext c) l d -> AguaL.evalE tier l=AguaL.Ok u ->
  regs d RAX=j -> Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<=U j ->
  Exits (tierStoreFallback c a tier) "ca_error"%string (fun t=>t=d).
Proof.
  intros Words Layout Simple Ready Cache ET AX Bound; unfold tierStoreFallback; destruct (isT (exprContext c) tier) eqn:Cached.
  - eapply tier_store_body_error; [exact Words|exact Layout|eapply cachedTier_use; [exact Cache|exact Cached|exact ET]|exact AX|exact Bound].
  - rewrite app_assoc; eapply exits_prefix; [exact (@loadTier_mask_correct c tier d u Simple Ready)|].
    intros mid V; eapply tier_store_body_error; [|exact Layout|exact (rv_value V)| |exact Bound].
    + eapply wordFacts_regFrame; [exact (rv_frame V)|unfold oneReg; discriminate|exact Words].
    + rewrite (rf_regs (rv_frame V) RAX ltac:(unfold oneReg; discriminate)); exact AX.
Qed.
Print Assumptions tier_store_fallback_correct.
Print Assumptions tier_store_fallback_error.
End AguaLTierStoreFallback.
