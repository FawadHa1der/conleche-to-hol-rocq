(** Optimized cached-tier word stores. Descriptor offsets are derived from
    the adjacent table layout and the actual masked RSI cache. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64ExitHoare AguaL AguaLCompilerLeaf AguaLCompileExpr
  AguaLArrayMemory AguaLHeapView AguaLTier AguaLTierIndex AguaLExprFacts AguaLErrorFacts AguaLByteCommand
  AguaLGen AguaLGenContract AguaLGenTierWord AguaLBceConnect AguaLGenErrorContract AguaLGenAnalysisRules
  AguaLCompileContext AguaLCompileStores AguaLCompileStmt AguaLGenStoreValue AguaLWordStorePrimitive
  AguaLGenStore AguaLGenStoreErrors AguaLTierStorePrefix.
Import ListNotations X64Words X64 X64Hoare X64ExitHoare AguaLCompilerLeaf AguaLCompileExpr
  AguaLArrayMemory AguaLHeapView AguaLTier AguaLTierIndex AguaLExprFacts AguaLErrorFacts AguaLByteCommand
  AguaLGen AguaLGenContract AguaLGenTierWord AguaLBceConnect AguaLGenErrorContract AguaLGenAnalysisRules
  AguaLCompileContext AguaLCompileStores AguaLCompileStmt AguaLGenStoreValue AguaLWordStorePrimitive
  AguaLGenStore AguaLGenStoreErrors AguaLTierStorePrefix.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenTierStore.
Definition genCachedStore c a tier i e := if isT (exprContext c) tier then
  genSt c (tdesc RSI (tWordLength (tab c) (AguaL.tier0 a))) (tdesc RSI (tWordBase (tab c) (AguaL.tier0 a)))
    (minimumTier (genContext c) a) (checkTier (genContext c) a tier i (minimumTier (genContext c) a)) i e (pool c)
  else None.
Theorem genCachedStore_correct c w l a tier i e d u j v code :
  genCachedStore c a tier i e=Some code -> AguaL.evalE tier l=AguaL.Ok u ->
  AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok v ->
  PoolPre c w l d i (pool c) -> PoolPre c w l d e (pool c) ->
  Layouts (exprContext c) i -> Layouts (exprContext c) e -> TierLayout (exprContext c) a ->
  WordFacts (exprContext c) w l d (AguaL.tierA a u) ->
  U j<Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))) ->
  Triple code (fun t=>t=d)
    (fun t=>WordStoreResult (fun r=>In r (pool c)) d (W (U (wordBase w (AguaL.tierA a u))+8*U j)) v t).
Proof.
  intros Code ET EI EV PI PV LI LV Layout Words Bound.
  unfold genCachedStore in Code; destruct (isT (exprContext c) tier) eqn:Cached; [|discriminate].
  assert (Mask : regs d RSI=tierBit u) by (eapply cachedTier_use; [exact (pool_cache PI)|exact Cached|exact ET]).
  pose proof (@pool_cached_tier_free c w l d i (pool c) tier PI Cached) as Free.
  destruct (getZ_exists_bound (AguaL.words (AguaL.heap l) (AguaL.tierA a u)) (i:=U j)
    ltac:(pose proof (U_range j); lia)) as [old Old].
  eapply genSt_correct with (n:=Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))));
    [exact Code|exact EI|exact EV|exact PI|exact PV|exact LI|exact LV|
     apply tdesc_free; [exact (pool_table PI)|exact Free]|apply tdesc_free; [exact (pool_table PI)|exact Free]|
     |pose proof (wordLengthFits Words); unfold wordModulus in *; lia|exact Bound| |].
  - change (load 8 (dmem d) (addr d (tdesc RSI (wordsLength (exprContext c) (AguaL.tier0 a))))=Some (Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))))).
    rewrite (@tdesc_word_length (exprContext c) a d RSI u Layout Mask); exact (wordLengthReads Words).
  - change (load 8 (dmem d) (addr d (tdesc RSI (wordsBase (exprContext c) (AguaL.tier0 a))))=Some (U (wordBase w (AguaL.tierA a u)))).
    rewrite (@tdesc_word_base (exprContext c) a d RSI u Layout Mask); exact (wordBaseReads Words).
  - exists (U old); eapply word_array_read; [exact (wordContents Words)|exact Old].
Qed.
Theorem genCachedStore_error c w l a tier i e d u code : genCachedStore c a tier i e=Some code ->
  AguaL.evalE tier l=AguaL.Ok u -> PoolPre c w l d i (pool c) -> PoolPre c w l d e (pool c) ->
  Layouts (exprContext c) i -> Layouts (exprContext c) e -> TierLayout (exprContext c) a ->
  WordFacts (exprContext c) w l d (AguaL.tierA a u) -> Analysis (genContext c) l ->
  (forall j v,AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok v ->
    Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<=U j) ->
  Exits code "ca_error"%string (fun t=>t=d).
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
Print Assumptions genCachedStore_correct.
Print Assumptions genCachedStore_error.
End AguaLGenTierStore.
