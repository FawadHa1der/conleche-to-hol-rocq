(** A pin insertion preserves the other three graphs, the scratch mode
    and every pool word. The target graph itself is treated separately. *)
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
  AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaExtraConstructorFrame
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
  AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaExtraConstructorFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinUnchanged.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque W U add.
Section Frames.
Variable c : constructor.
Variables m t : mem.
Hypothesis F : Footprint c m t.

Lemma elsewhere d k : constructorKind c <> k -> constructorKind d = k ->
  StoreReadFrame (constructorSchema d) m t.
Proof.
  intros Different Kind. apply (other _ _ _ _ F).
  intro E. subst d. exact (Different Kind).
Qed.

Lemma names graph :
  constructorKind c <> NameKind -> NameStores graph m -> NameStores graph t.
Proof.
  intros Different N. exact (name_stores_read_frame _ _ _
    (elsewhere CAnon _ Different eq_refl) (elsewhere CStr _ Different eq_refl)
    (elsewhere CNum _ Different eq_refl) (arrays _ _ _ F (W 0)) (arrays _ _ _ F (W 1)) N).
Qed.

Lemma levels graph :
  constructorKind c <> LevelKind -> LevelStores graph m -> LevelStores graph t.
Proof.
  intros Different [Zero [Succ [Max [IMax Param]]]].
  assert (Fields : forall d, constructorKind d = LevelKind ->
    StoreReadFrame (constructorSchema d) m t)
    by (intros d Kind; exact (elsewhere d _ Different Kind)).
  assert (Columns : forall a, a = 55%nat \/ a = 56%nat \/ a = 57%nat ->
    forall u, words t (tierA a u) = words m (tierA a u)).
  { intros a [E|[E|E]] u; subst a; apply (extra_arrays _ _ _ _ F);
      destruct c; first [discriminate|exfalso; apply Different; reflexivity]. }
  split; [eapply read_framed_nullary_store; [apply Fields; reflexivity|exact Zero]|].
  split; [eapply read_framed_word_column;
    [apply Fields; reflexivity|apply Columns; left; reflexivity|exact Succ]|].
  split; [eapply read_framed_packed_column;
    [apply Fields; reflexivity|apply Columns; right; left; reflexivity|exact Max]|].
  split; [eapply read_framed_packed_column;
    [apply Fields; reflexivity|apply Columns; right; right; reflexivity|exact IMax]|].
  eapply read_framed_word_store; [apply Fields; reflexivity|exact Param].
Qed.

Lemma pool_words address : poolRead t address = poolRead m address.
Proof. unfold poolRead,readWord. rewrite (arrays _ _ _ F). reflexivity. Qed.

Lemma lists graph :
  constructorKind c <> LevelsKind -> UniverseListsObserved graph m ->
  UniverseListsObserved graph t.
Proof.
  intros Different [Flag [Low High]].
  pose proof (elsewhere CLevels _ Different eq_refl) as R.
  assert (Words : forall n base i, poolWordsFrom n t base i = poolWordsFrom n m base i).
  { induction n as [|n IH]; intros base i; [reflexivity|].
    cbn [poolWordsFrom]. rewrite IH,pool_words. reflexivity. }
  assert (Tier : forall rows u, U u < 2 -> UniverseListTierObserved rows m u ->
    UniverseListTierObserved rows t u).
  { intros rows u Small [Count Fields]. constructor.
    - rewrite (read_frame_count _ _ _ R u Small). exact Count.
    - intros i key At. unfold universeListRecord,poolWords.
      rewrite !(read_framed_field _ m t u i _ R),Words. exact (Fields i key At). }
  split.
  - rewrite (read_frame_open _ _ _ R). exact Flag.
  - exact (conj (Tier _ (W 0) eq_refl Low) (Tier _ (W 1) eq_refl High)).
Qed.

Lemma tier rows u :
  constructorKind c <> ExprKind -> U u < 2 -> ExprTierObserved rows m u ->
  ExprTierObserved rows t u.
Proof.
  intros Different Small Before. constructor.
  all: apply expr_rows_read_frame with (m:=m);
    [exact Small|eapply elsewhere; [exact Different|reflexivity]|exact pool_words|].
  - exact (expr_bvars rows m u Before).
  - exact (expr_fvars rows m u Before).
  - exact (expr_sorts rows m u Before).
  - exact (expr_consts rows m u Before).
  - exact (expr_apps rows m u Before).
  - exact (expr_lams rows m u Before).
  - exact (expr_foralls rows m u Before).
  - exact (expr_lets rows m u Before).
  - exact (expr_lits rows m u Before).
  - exact (expr_projs rows m u Before).
Qed.
Lemma expressions graph :
  constructorKind c <> ExprKind -> ExprObserved graph m -> ExprObserved graph t.
Proof.
  intros Different [Flag [Low High]]. split.
  - rewrite (flag _ _ _ F). exact Flag.
  - exact (conj (tier _ (W 0) Different eq_refl Low) (tier _ (W 1) Different eq_refl High)).
Qed.

Lemma closed old fresh :
  LevelStores old m -> levelScratchOpen old = false ->
  LevelStores fresh t -> levelScratchOpen fresh = false.
Proof.
  intros Before Off After.
  rewrite <- (proj1 (level_stores_observed _ _ After)),(flag _ _ _ F),
    (proj1 (level_stores_observed _ _ Before)). exact Off.
Qed.
End Frames.

End AguaLPendingPinUnchanged.
Print Assumptions AguaLPendingPinUnchanged.names
  AguaLPendingPinUnchanged.levels
  AguaLPendingPinUnchanged.lists
  AguaLPendingPinUnchanged.expressions
  AguaLPendingPinUnchanged.closed.
