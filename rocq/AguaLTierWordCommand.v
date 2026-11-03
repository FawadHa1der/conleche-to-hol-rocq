(** Complete St64T command lowering for the simple tier expressions required
    by upstream Stmt.wf, including optimized and fallback paths and errors. *)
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
Module AguaLTierWordCommand.
Record TierPre c w l d a tier i e u budget : Prop := {
  tier_pair : PairPre c w l d i e budget;
  tier_index_pool : PoolPre c w l d i (pool c);
  tier_value_pool : PoolPre c w l d e (pool c);
  tier_simple : isSimple tier=true;
  tier_source : Facts (exprContext c) w l d tier;
  tier_source_safe : Safe (exprContext c) w l d tier (pairRegion c d i e);
  tier_layout : TierLayout (exprContext c) a;
  tier_array : WordFacts (exprContext c) w l d (AguaL.tierA a u);
  tier_array_safe : WordSafe (exprContext c) w l d (AguaL.tierA a u) (pairRegion c d i e)
}.
Definition tierWordRegion w a u j := region (W (U (wordBase w (AguaL.tierA a u))+8*U j)) 8.
Definition TierSeparated c w d a u j :=
  wordSafe (tierWordRegion w a u j) (descriptor d (wordsLength (exprContext c) (AguaL.tierA a u))) /\
  wordSafe (tierWordRegion w a u j) (descriptor d (halvesLength (exprContext c) (AguaL.tierA a u))) /\
  wordSafe (tierWordRegion w a u j) (descriptor d (wordsBase (exprContext c) (AguaL.tierA a u))).
Record TierResult c w l d a i e u j v t : Prop := {
  tier_result_array : WordFacts (exprContext c) w (AguaL.setHeap l (AguaL.set64 (AguaL.heap l) (AguaL.tierA a u) j v)) t (AguaL.tierA a u);
  tier_result_frame : FullFrame (wordRegisters c) (union (pairRegion c d i e) (tierWordRegion w a u j)) d t
}.
Lemma compileTierStore_factor c a tier i e : compileTierStore c a tier i e=
  match genCachedStore c a tier i e with Some code=>code|None=>evalStore c i e++tierStoreFallback c a tier end.
Proof. unfold compileTierStore,genCachedStore,tierStoreFallback,tierStoreBody; destruct (isT (exprContext c) tier); reflexivity. Qed.
Theorem compile_st64t_correct c w l d path a tier i e u j v budget :
  AguaL.evalE tier l=AguaL.Ok u -> AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok v ->
  U j<Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))) ->
  TierPre c w l d a tier i e u budget -> TierSeparated c w d a u j ->
  Triple (compileS c path (AguaL.St64T a tier i e)) (fun t=>t=d) (fun t=>TierResult c w l d a i e u j v t).
Proof.
  intros ET EI EV Bound P [SL [SH SB]]; destruct (pre_layouts (tier_pair P)) as [LI LE].
  change (Triple (compileTierStore c a tier i e) (fun t=>t=d) (fun t=>TierResult c w l d a i e u j v t)).
  rewrite compileTierStore_factor; destruct (genCachedStore c a tier i e) as [code|] eqn:Gen.
  - eapply triple_weaken; [intros t Eq; exact Eq| |eapply genCachedStore_correct;
      [exact Gen|exact ET|exact EI|exact EV|exact (tier_index_pool P)|exact (tier_value_pool P)|exact LI|exact LE|
       exact (tier_layout P)|exact (tier_array P)|exact Bound]].
    intros out Store; constructor.
    + eapply wordFacts_full_stored with (A:=fun r=>In r (pool c));
        [exact (tier_array P)|exact (pool_table (tier_index_pool P))|pose proof (U_range j); lia|exact Store|exact SL|exact SH|exact SB].
    + eapply full_weaken; [intros r R; left; exact R|intros q Q; right; exact Q|exact (word_store_frame Store)].
  - eapply AguaLGenContract.AguaLGenContract.triple_bind;
      [exact (@evalStore_correct c w l i e d j v budget EI EV (tier_pair P))|].
    intros mid Pair; pose proof (wordFacts_frame (tier_array P) (tier_array_safe P) (pair_frame Pair)) as MidWords.
    eapply triple_weaken with (Q:=fun t=>WordStoreResult (oneReg RCX) mid (W (U (wordBase w (AguaL.tierA a u))+8*U j)) v t);
      [intros t Eq; exact Eq| |eapply tier_store_fallback_correct;
        [exact MidWords|exact (tier_layout P)|exact (tier_simple P)| | |exact ET|exact (pair_index Pair)|exact (pair_value Pair)|exact Bound]].
    + intros out Store; constructor.
      * eapply wordFacts_full_stored with (A:=oneReg RCX); [exact MidWords|unfold oneReg; discriminate|
          pose proof (U_range j); lia|exact Store| | |].
        -- rewrite (descriptor_frame _ (pair_frame Pair)); exact SL.
        -- rewrite (descriptor_frame _ (pair_frame Pair)); exact SH.
        -- rewrite (descriptor_frame _ (pair_frame Pair)); exact SB.
      * eapply full_weaken with (A:=regUnion scratch (oneReg RCX));
          [intros r [R|Eq]; right; [exact R|unfold oneReg in Eq; subst r; unfold scratch; auto]|intros q Q; exact Q|].
        eapply full_trans; [apply full_from_memory; [auto|exact (pair_frame Pair)]|exact (word_store_frame Store)].
    + eapply facts_simple; [eapply facts_frame; [exact (tier_source P)|exact (tier_source_safe P)|exact (pair_frame Pair)]|
        exact (tier_simple P)|exact ET].
    + eapply cachedTier_frame; [exact (pre_cached (tier_pair P))|exact (pair_frame Pair)].
Qed.
Theorem compile_st64t_error c w l d path a tier i e u budget p run err :
  AguaL.evalE tier l=AguaL.Ok u -> AguaL.step p run (AguaL.St64T a tier i e) l=AguaL.Error err ->
  TierPre c w l d a tier i e u budget -> Analysis (genContext c) l ->
  err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.St64T a tier i e)) "ca_error"%string (fun t=>t=d).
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
  split; [exact Err|]; change (Exits (compileTierStore c a tier i e) "ca_error"%string (fun t=>t=d)).
  rewrite compileTierStore_factor; destruct (genCachedStore c a tier i e) as [code|] eqn:Gen.
  - eapply genCachedStore_error; [exact Gen|exact ET|exact (tier_index_pool P)|exact (tier_value_pool P)|exact LI|exact LE|
      exact (tier_layout P)|exact (tier_array P)|exact Analysis|exact Failure].
  - destruct (AguaL.evalE i l) as [j|ei] eqn:EI; [destruct (AguaL.evalE e l) as [v|ee] eqn:EV|].
    + eapply exits_prefix; [exact (@evalStore_correct c w l i e d j v budget EI EV (tier_pair P))|].
      intros mid Pair; eapply tier_store_fallback_error;
        [eapply wordFacts_frame; [exact (tier_array P)|exact (tier_array_safe P)|exact (pair_frame Pair)]|
         exact (tier_layout P)|exact (tier_simple P)| | |exact ET|exact (pair_index Pair)|apply (Failure j v); reflexivity].
      * eapply facts_simple; [eapply facts_frame; [exact (tier_source P)|exact (tier_source_safe P)|exact (pair_frame Pair)]|
          exact (tier_simple P)|exact ET].
      * eapply cachedTier_frame; [exact (pre_cached (tier_pair P))|exact (pair_frame Pair)].
    + apply exits_suffix; eapply evalStore_error; [rewrite EI,EV; reflexivity|exact (tier_pair P)].
    + apply exits_suffix; eapply evalStore_error; [rewrite EI; reflexivity|exact (tier_pair P)].
Qed.
Print Assumptions compile_st64t_correct.
Print Assumptions compile_st64t_error.
End AguaLTierWordCommand.
