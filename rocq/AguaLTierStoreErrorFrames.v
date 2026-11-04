(** Cached and computed fallback tier-store errors preserve caller memory. *)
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
From ConLeche Require Import X64Frames X64FrameExit AguaLTierStoreFallback AguaLStoreErrorFrames.
Import X64Frames X64FrameExit AguaLTierStoreFallback AguaLStoreErrorFrames.
Module AguaLTierStoreErrorFrames.
Theorem tier_store_body_error_frame A c w l a r d u j :
  WordFacts (exprContext c) w l d (AguaL.tierA a u) -> TierLayout (exprContext c) a -> regs d r=tierBit u ->
  regs d RAX=j -> Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<=U j ->
  FrameExits (tierStoreBody c a r) "ca_error"%string A d.
Proof.
  intros Words Layout Mask AX Bound; unfold tierStoreBody.
  change (FrameExits (checkedStore WordStore (tdesc r (wordsLength (exprContext c) (AguaL.tier0 a)))
    (tdesc r (wordsBase (exprContext c) (AguaL.tier0 a)))) "ca_error"%string A d).
  eapply checkedStore_error_frame with (n:=Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))));
    [rewrite (@tdesc_word_length (exprContext c) a d r u Layout Mask); exact (wordLengthReads Words)|
     pose proof (wordLengthFits Words); unfold wordModulus in *; lia|rewrite AX; exact Bound].
Qed.
Theorem tier_store_fallback_error_frame A c w l a tier d u j :
  WordFacts (exprContext c) w l d (AguaL.tierA a u) -> TierLayout (exprContext c) a ->
  isSimple tier=true -> Ready (leafContext (exprContext c)) tier d u ->
  CachedTier (exprContext c) l d -> AguaL.evalE tier l=AguaL.Ok u ->
  regs d RAX=j -> Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<=U j ->
  FrameExits (tierStoreFallback c a tier) "ca_error"%string A d.
Proof.
  intros Words Layout Simple Ready Cache ET AX Bound; unfold tierStoreFallback; destruct (isT (exprContext c) tier) eqn:Cached.
  - eapply tier_store_body_error_frame; [exact Words|exact Layout|eapply cachedTier_use; [exact Cache|exact Cached|exact ET]|exact AX|exact Bound].
  - rewrite app_assoc; eapply frame_exits_prefix; [exact (@loadTier_mask_correct c tier d u Simple Ready)|].
    intros mid V; split; [eapply rf_scratch with (A:=oneReg RCX); [intros r Eq; unfold oneReg in Eq; subst r; unfold scratch; auto|exact (rv_frame V)]|].
    eapply tier_store_body_error_frame; [|exact Layout|exact (rv_value V)| |exact Bound].
    + eapply wordFacts_regFrame; [exact (rv_frame V)|unfold oneReg; discriminate|exact Words].
    + rewrite (rf_regs (rv_frame V) RAX ltac:(unfold oneReg; discriminate)); exact AX.
Qed.
Print Assumptions tier_store_fallback_error_frame.
End AguaLTierStoreErrorFrames.
