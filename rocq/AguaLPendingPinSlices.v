(** Universe-list view preservation and the two slice bounds. Each
    push needs only its own incoming offset and length to fit the old pool.
    The old tier bounds are transported using the actual record footprint. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaHandle AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
  AguaLArenaNameStores AguaLArenaNameGraphExtension AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical
  AguaLArenaLevelMetadataPreservation AguaLArenaNameLevelInvariant
  AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprReadFrame
  AguaLArenaExprBvarExtension AguaLArenaPoolReadback
  AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLPendingPinRecord AguaLPendingPinWrites AguaLArenaTable
  AguaLArenaExprPhysical AguaLArenaPairFields AguaLPendingPinUnchanged
  AguaLArenaSlots AguaLArenaLiteralPoolBounded AguaLArenaUniverseListPoolBounded AguaLPendingPinRows AguaLArenaSchemaArrays
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaHandle AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
  AguaLArenaNameStores AguaLArenaNameGraphExtension AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical
  AguaLArenaLevelMetadataPreservation AguaLArenaNameLevelInvariant
  AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprReadFrame
  AguaLArenaExprBvarExtension AguaLArenaPoolReadback
  AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLPendingPinRecord AguaLPendingPinWrites AguaLArenaTable
  AguaLArenaExprPhysical AguaLArenaPairFields AguaLPendingPinUnchanged
  AguaLArenaSlots AguaLArenaLiteralPoolBounded AguaLArenaUniverseListPoolBounded AguaLPendingPinRows AguaLArenaSchemaArrays.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinSlices.
Local Opaque U AguaLArenaHandle.decode AguaLArenaHandle.tier AguaLArenaHandle.isWide AguaLArenaHandle.tag AguaLArenaHandle.index.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque W U add poolTop.
Lemma level_lists m t vs graph :
  Footprint CLevels m t -> Added CLevels m t vs ->
  UniverseListsObserved graph m ->
  exists after, UniverseListsObserved after t /\ UniverseListViewsExtend graph after.
Proof.
  intros F Add [Flag [[Low Rows] [High Other]]].
  assert (Words : forall n base i, poolWordsFrom n t base i = poolWordsFrom n m base i).
  { induction n as [|n IH]; intros base i; [reflexivity|].
    cbn [poolWordsFrom]. rewrite IH,(pool_words _ _ _ F). reflexivity. }
  assert (Keep : forall i a, U i < size CLevels m ->
    universeListRecord m (W 0) i = a -> universeListRecord t (W 0) i = a).
  { intros i a Live At. unfold universeListRecord,poolWords.
    rewrite (original _ _ _ _ Add i (W 0) Live eq_refl),
      (original _ _ _ _ Add i (W 1) Live eq_refl),Words. exact At. }
  destruct (grow (list word) LevelsKind (persistentUniverseLists graph) CLevels
    (fun h i a => universeListRecord h (W 0) i = a) m t vs
    Add (conj Low Rows) Keep (ex_intro _ (universeListRecord t (W 0)
      (count (constructorSchema CLevels) m (W 0))) eq_refl))
    as (later & [New Fresh] & Ext).
  exists (UniverseListGraph later (scratchUniverseLists graph) (universeListsOpen graph)).
  split.
  - split; [rewrite (flag _ _ _ F); exact Flag|].
    split; [constructor; [exact New|exact Fresh]|].
    constructor.
    + rewrite (scratch_count _ _ _ _ Add). exact High.
    + intros i a At. unfold universeListRecord,poolWords.
      rewrite !(scratch_fields _ _ _ _ Add),Words. exact (Other _ _ At).
  - intros h a At. unfold universeListView in *. cbn [universeListsOpen].
    destruct (U h <? hmodulus); [|discriminate].
    cbv zeta in At |- *. set (decoded := (@decode LevelsKind h)) in *. clearbody decoded.
    destruct ((AguaLArenaHandle.tier decoded =? 0) || universeListsOpen graph);
      [|discriminate].
    destruct (isWide decoded); [discriminate|].
    destruct (tag decoded =? 0); [|discriminate].
    unfold universeListRowsAt in *. cbn [persistentUniverseLists scratchUniverseLists].
    destruct (AguaLArenaHandle.tier decoded =? 0);
      [exact (Ext _ _ At)|exact At].
Qed.

Definition Slice m tail :=
  U (nth 0 tail (W 0)) + U (nth 1 tail (W 0)) <= U (poolTop m).
Definition Bounded c a b m := forall u i,
  U u < 2 -> U i < U (count (constructorSchema c) m u) ->
  U (field (constructorSchema c) m u i a) +
  U (field (constructorSchema c) m u i b) <= U (poolTop m).

Lemma step_bound c m t vs a b :
  Footprint c m t -> Added c m t vs ->
  U a < U (recordWidth (constructorSchema c)) ->
  U b < U (recordWidth (constructorSchema c)) ->
  U (getD (W 0) vs (U a)) + U (getD (W 0) vs (U b)) <= U (poolTop m) ->
  Bounded c a b m -> Bounded c a b t.
Proof.
  intros F Add A B Slice Old u i Tier Live. rewrite (top _ _ _ F).
  destruct (tier_small_cases u Tier) as [Same|Same]; subst u.
  - destruct (Z_lt_dec (U i) (size c m)) as [Inside|Outside].
    + rewrite (original _ _ _ _ Add i a Inside A),(original _ _ _ _ Add i b Inside B).
      exact (Old _ _ Tier Inside).
    + assert (Same : i = count (constructorSchema c) m (W 0)).
      { apply U_injective. pose proof (length_change _ _ _ _ Add) as Change.
        unfold size in Change,Outside. lia. }
      subst i. rewrite (fresh _ _ _ _ Add a A),(fresh _ _ _ _ Add b B). exact Slice.
  - rewrite (scratch_count _ _ _ _ Add) in Live.
    rewrite !(scratch_fields _ _ _ _ Add). exact (Old _ _ Tier Live).
Qed.

Theorem lit_bound m t tail :
  Footprint CLit m t -> Added CLit m t (written CLit tail) ->
  Slice m tail -> LiteralPoolBounded m -> LiteralPoolBounded t.
Proof.
  intros F Add Fits.
  exact (step_bound CLit _ _ _ (W 1) (W 2) F Add eq_refl eq_refl Fits).
Qed.

Theorem ls_bound m t tail :
  Footprint CLevels m t -> Added CLevels m t (written CLevels tail) ->
  Slice m tail -> UniverseListPoolBounded m -> UniverseListPoolBounded t.
Proof.
  intros F Add Fits.
  exact (step_bound CLevels _ _ _ (W 0) (W 1) F Add eq_refl eq_refl Fits).
Qed.

End AguaLPendingPinSlices.
Print Assumptions AguaLPendingPinSlices.level_lists
  AguaLPendingPinSlices.step_bound
  AguaLPendingPinSlices.lit_bound
  AguaLPendingPinSlices.ls_bound.
