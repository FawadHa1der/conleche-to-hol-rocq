(** The frontier and bounds needed by pin interning are already present
    in the frontend state. A pool append can change the backing array
    without changing any live name, expression or universe-list slice. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLArenaStoreReadFrame AguaLArenaTable
  AguaLArenaNameLevelInvariant AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded
  AguaLArenaUniverseListPhysical AguaLArenaUniverseListPoolBounded
  AguaLArenaPoolAddress AguaLFrontPoolRoom AguaLFrontStrPutPool AguaLFrontPoolFinish
  AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame AguaLFrontStringExprObserved
  AguaLFrontTenSourceState AguaLFrontEightSourceState
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLArenaStoreReadFrame AguaLArenaTable
  AguaLArenaNameLevelInvariant AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded
  AguaLArenaUniverseListPhysical AguaLArenaUniverseListPoolBounded
  AguaLArenaPoolAddress AguaLFrontPoolRoom AguaLFrontStrPutPool AguaLFrontPoolFinish
  AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame AguaLFrontStringExprObserved
  AguaLFrontTenSourceState AguaLFrontEightSourceState.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinResources.
Local Notation P := AguaCheckerSourceProgram.

Definition Resources m :=
  PoolOK m /\ NamePoolBounded m /\ LiteralPoolBounded m /\ UniverseListPoolBounded m.

Theorem prepared names levels lists graph persistent scratch m handles nameHandles levelHandles st :
  TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st ->
  Resources m.
Proof.
  intros [[_ Pool Names Literals Lists _ _ _ _ _ _ _] _].
  exact (conj Pool (conj Names (conj Literals Lists))).
Qed.

Local Opaque U W add poolTop poolIndex poolTier.

Lemma list_tier rows m t u :
  StringWriteFrame m t -> PoolPrefixAgree m t (poolTop m) ->
  UniverseListPoolBounded m -> U u < 2 -> UniverseListTierObserved rows m u ->
  UniverseListTierObserved rows t u.
Proof.
  intros Frame Prefix Bounded Tier [Count Fields]. constructor.
  - rewrite (string_constructor_count CLevels m t u Tier Frame). exact Count.
  - intros i key Row. unfold universeListRecord.
    rewrite !(string_constructor_field CLevels m t u i _ Frame).
    assert (Live : U i < U (count (constructorSchema CLevels) m u)).
    { rewrite Count. pose proof (U_range i).
      assert (Inside : (Z.to_nat (U i) < List.length (AguaLArenaTable.nodes rows))%nat).
      { apply nth_error_Some. rewrite Row. discriminate. }
      lia.
    }
    rewrite (pool_words_prefix _ _ _ _ _ Prefix (Bounded u i Tier Live)).
    exact (Fields _ _ Row).
Qed.

Lemma pool x m t :
  Resources m -> StringWriteFrame m t -> PoolPrefixAgree m t (poolTop m) ->
  Observed x m -> Observed x t.
Proof.
  intros [_ [Names [Literals Lists]]] Frame Prefix [State [[Flag [Low High]] Expr]].
  split.
  - exact (string_invariant_frame _ _ _ _ Frame Prefix Names State).
  - split.
    + split.
      * rewrite (string_open _ _ Frame). exact Flag.
      * exact (conj (list_tier _ _ _ (W 0) Frame Prefix Lists eq_refl Low)
                    (list_tier _ _ _ (W 1) Frame Prefix Lists eq_refl High)).
    + exact (string_expr_observed _ _ _ Frame Prefix Literals Expr).
Qed.

Definition Current x m := Resources m /\ Grown x m.

Lemma begin_state x m : Observed x m -> Closed x -> Resources m -> Current x m.
Proof.
  intros At Off Live. split; [exact Live|]. exists x.
  exact (conj At (conj Off (AguaLPendingGraphState.refl x))).
Qed.

Lemma append x m t n :
  Current x m -> StringWriteFrame m t -> PoolPrefixAgree m t (poolTop m) ->
  poolTop t = add (poolTop m) n -> PoolRoom m (poolTop m) n -> Current x t.
Proof.
  intros [Live (y & At & Off & Grow)] Frame Prefix New Room.
  pose proof Live as [OK [Names [Literals Lists]]].
  assert (Top : U (poolTop m) <= U (poolTop t)).
  { rewrite New,pool_slice_add_unsigned by
      exact (pool_room_small m _ _ (pool_ok_small _ OK) Room).
    pose proof (U_range n). lia. }
  split.
  - exact (conj (pool_ok_append _ _ _ OK Frame New Room)
      (conj (string_write_pool_bounded _ _ Frame Top Names)
      (conj (literal_pool_bounded_string _ _ Frame Top Literals)
            (universe_list_pool_bounded_frame _ _ Frame Top Lists)))).
  - exists y. exact (conj (pool _ _ _ Live Frame Prefix At) (conj Off Grow)).
Qed.

Lemma stable x m t :
  Reads m t -> poolTop t = poolTop m -> poolSavedTop t = poolSavedTop m ->
  Current x m -> Current x t.
Proof.
  intros Frame Top Saved [[OK [NB [LB UB]]] (y & At & Off & Grow)].
  pose proof Frame as [Stores [Arrays _]].
  assert (Low : words t (tier0 0) = words m (tier0 0)) by exact (Arrays (W 0)).
  assert (High : words t (Tiered 0 true) = words m (Tiered 0 true)) by exact (Arrays (W 1)).
  split; [|exists y; exact (conj (AguaLPendingGraphState.read _ _ _ Frame At) (conj Off Grow))].
  split.
  - unfold PoolOK,poolCapacity.
    rewrite Top,Saved,(read_frame_control_size _ _ _ (Stores CAnon)),Low,High,Arrays.
    exact OK.
  - split; [|split]; intros u i Tier Index;
      rewrite Top.
    + rewrite (read_frame_count _ _ _ (Stores CStr) u Tier) in Index.
      rewrite !(read_framed_field _ m t u i _ (Stores CStr)). exact (NB _ _ Tier Index).
    + rewrite (read_frame_count _ _ _ (Stores CLit) u Tier) in Index.
      rewrite !(read_framed_field _ m t u i _ (Stores CLit)). exact (LB _ _ Tier Index).
    + rewrite (read_frame_count _ _ _ (Stores CLevels) u Tier) in Index.
      rewrite !(read_framed_field _ m t u i _ (Stores CLevels)). exact (UB _ _ Tier Index).
Qed.

End AguaLPendingPinResources.
Print Assumptions AguaLPendingPinResources.prepared
  AguaLPendingPinResources.pool
  AguaLPendingPinResources.append
  AguaLPendingPinResources.stable.
