(** Optimized cached-tier store failures retain the actual register pool. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegisterExit AguaL AguaLCompilerLeaf AguaLCompileExpr
  AguaLArrayMemory AguaLHeapView AguaLTier AguaLTierIndex AguaLExprFacts AguaLErrorFacts AguaLByteCommand
  AguaLGen AguaLGenContract AguaLGenTierWord AguaLBceConnect AguaLGenFramedErrorContract AguaLGenAnalysisRules
  AguaLCompileContext AguaLCompileStores AguaLCompileStmt AguaLGenStoreValue AguaLWordStorePrimitive
  AguaLGenStore AguaLGenStoreErrorFrames AguaLTierStorePrefix.
Import ListNotations X64Words X64 X64Hoare X64RegisterExit AguaLCompilerLeaf AguaLCompileExpr
  AguaLArrayMemory AguaLHeapView AguaLTier AguaLTierIndex AguaLExprFacts AguaLErrorFacts AguaLByteCommand
  AguaLGen AguaLGenContract AguaLGenTierWord AguaLBceConnect AguaLGenFramedErrorContract AguaLGenAnalysisRules
  AguaLCompileContext AguaLCompileStores AguaLCompileStmt AguaLGenStoreValue AguaLWordStorePrimitive
  AguaLGenStore AguaLGenStoreErrorFrames AguaLTierStorePrefix.
Open Scope Z_scope.
Set Implicit Arguments.
From ConLeche Require Import AguaLGenTierStore.
Import AguaLGenTierStore.
Module AguaLGenTierStoreFrames.
Theorem genCachedStore_error_frame c w l a tier i e d u code : genCachedStore c a tier i e=Some code ->
  AguaL.evalE tier l=AguaL.Ok u -> PoolPre c w l d i (pool c) -> PoolPre c w l d e (pool c) ->
  Layouts (exprContext c) i -> Layouts (exprContext c) e -> TierLayout (exprContext c) a ->
  WordFacts (exprContext c) w l d (AguaL.tierA a u) -> Analysis (genContext c) l ->
  (forall j v,AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok v ->
    Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<=U j) ->
  RegExits code "ca_error"%string (fun r=>In r (pool c)) d.
Proof.
  intros Code ET PI PV LI LV Layout Words Analysis Failure.
  unfold genCachedStore in Code; destruct (isT (exprContext c) tier) eqn:Cached; [|discriminate].
  assert (Mask : regs d RSI=tierBit u) by (eapply cachedTier_use; [exact (pool_cache PI)|exact Cached|exact ET]).
  pose proof (@pool_cached_tier_free c w l d i (pool c) tier PI Cached) as Free.
  pose proof (@minimum_tier (genContext c) l a u (analysis_minimum Analysis)) as Min.
  eapply genSt_error with (n:=Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))); [exact Code|exact PI|exact PV|exact LI|exact LV|exact Analysis|
    apply tdesc_free; [exact (pool_table PI)|exact Free]| |pose proof (wordLengthFits Words); unfold wordModulus in *; lia|
    exact Min|exact Failure|].
  - change (load 8 (dmem d) (addr d (tdesc RSI (wordsLength (exprContext c) (AguaL.tier0 a))))=Some (Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))))).
    rewrite (@tdesc_word_length (exprContext c) a d RSI u Layout Mask); exact (wordLengthReads Words).
  - intros j EI Check; eapply analysis_tier; [exact Analysis|exact Min|exact Check|exact ET|exact EI].
Qed.
Print Assumptions genCachedStore_error_frame.
End AguaLGenTierStoreFrames.
