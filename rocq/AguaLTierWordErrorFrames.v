(** Full optimized/fallback tier-word-store failure frame correspondence. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaL AguaLTemps AguaLCompileExpr AguaLHeapView AguaLTier AguaLExprFacts AguaLExprBinary AguaLExprContract
  AguaLBoundsOnly AguaLGenErrorContract AguaLGenStoreValue AguaLCompileContext AguaLCompileStmt
  AguaLEvalStore AguaLWordStorePrimitive AguaLWordHeapStore AguaLWordCommand AguaLGenTierStore AguaLTierStoreFallback.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaLTemps AguaLCompileExpr AguaLHeapView AguaLTier AguaLExprFacts AguaLExprBinary AguaLExprContract
  AguaLBoundsOnly AguaLGenErrorContract AguaLGenStoreValue AguaLCompileContext AguaLCompileStmt
  AguaLEvalStore AguaLWordStorePrimitive AguaLWordHeapStore AguaLWordCommand AguaLGenTierStore AguaLTierStoreFallback.
Open Scope Z_scope.
Set Implicit Arguments.
From ConLeche Require Import X64FrameExit X64FullExit AguaLTierWordCommand AguaLGenTierStoreFrames AguaLTierStoreErrorFrames AguaLEvalStoreFrames AguaLDirectReturnFacts.
Import X64FrameExit X64FullExit AguaLTierWordCommand AguaLGenTierStoreFrames AguaLTierStoreErrorFrames AguaLEvalStoreFrames AguaLDirectReturnFacts.
Module AguaLTierWordErrorFrames.
Theorem compile_st64t_error_frame c w l d path a tier i e u budget p run err :
  AguaL.evalE tier l=AguaL.Ok u -> AguaL.step p run (AguaL.St64T a tier i e) l=AguaL.Error err ->
  TierPre c w l d a tier i e u budget -> Analysis (genContext c) l ->
  err=AguaL.OutOfBounds /\ FullExits (compileS c path (AguaL.St64T a tier i e)) "ca_error"%string (fun r=>In r (pool c)) (pairRegion c d i e) d.
Proof.
  intros ET Error P Analysis; cbn [AguaL.step] in Error; rewrite ET in Error; cbn [AguaL.bind] in Error.
  destruct (pre_layouts (tier_pair P)) as [LI LE].
  assert (Failure : forall j v,AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok v ->
    Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<=U j).
  { intros j v EI EV; rewrite EI,EV in Error; cbn [AguaL.bind] in Error.
    unfold AguaL.bound in Error; destruct (U j <? Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))) eqn:B;
      [discriminate|apply Z.ltb_ge,B]. }
  assert (Err : err=AguaL.OutOfBounds).
  { destruct (AguaL.evalE i l) as [j|ei] eqn:EI.
    - destruct (AguaL.evalE e l) as [v|ee] eqn:EV.
      + cbn [AguaL.bind] in Error; destruct (AguaL.bound j (AguaL.words (AguaL.heap l) (AguaL.tierA a u))); [discriminate|congruence].
      + inversion Error; subst err; eapply evalE_error_is_bounds; exact EV.
    - inversion Error; subst err; eapply evalE_error_is_bounds; exact EI. }
  split; [exact Err|]; change (FullExits (compileTierStore c a tier i e) "ca_error"%string (fun r=>In r (pool c)) (pairRegion c d i e) d).
  rewrite compileTierStore_factor; destruct (genCachedStore c a tier i e) as [code|] eqn:Gen.
  - apply full_exits_register; eapply genCachedStore_error_frame; [exact Gen|exact ET|exact (tier_index_pool P)|exact (tier_value_pool P)|exact LI|exact LE|
      exact (tier_layout P)|exact (tier_array P)|exact Analysis|exact Failure].
  - apply full_exits_memory; [apply scratch_in_pool|].
    destruct (AguaL.evalE i l) as [j|ei] eqn:EI; [destruct (AguaL.evalE e l) as [v|ee] eqn:EV|].
    + eapply frame_exits_prefix; [exact (@evalStore_correct c w l i e d j v budget EI EV (tier_pair P))|].
      intros mid Pair; split; [exact (pair_frame Pair)|]. eapply tier_store_fallback_error_frame;
        [eapply wordFacts_frame; [exact (tier_array P)|exact (tier_array_safe P)|exact (pair_frame Pair)]|
         exact (tier_layout P)|exact (tier_simple P)| | |exact ET|exact (pair_index Pair)|apply (Failure j v); reflexivity].
      * eapply facts_simple; [eapply facts_frame; [exact (tier_source P)|exact (tier_source_safe P)|exact (pair_frame Pair)]|
          exact (tier_simple P)|exact ET].
      * eapply cachedTier_frame; [exact (pre_cached (tier_pair P))|exact (pair_frame Pair)].
    + apply frame_exits_suffix; eapply evalStore_error_frame; [rewrite EI,EV; reflexivity|exact (tier_pair P)].
    + apply frame_exits_suffix; eapply evalStore_error_frame; [rewrite EI; reflexivity|exact (tier_pair P)].
Qed.
Print Assumptions compile_st64t_error_frame.
End AguaLTierWordErrorFrames.
