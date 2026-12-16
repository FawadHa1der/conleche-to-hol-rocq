(** The actual copying loop preserves every table and every observed
    field, including the FNV storage relation and both literal formats.
    Only live old records need the non-overlap bound. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaStoreReadFrame
  AguaLArenaReadFrameStores AguaLArenaFingerprintGrowth AguaLArenaNameGraph
  AguaLArenaNameStores AguaLArenaNamePhysical AguaLArenaNameStoreObservation
  AguaLArenaNameStringRecord AguaLArenaNameStringRelation AguaLArenaNameNumberRelation
  AguaLArenaNameLiveSliceFrame AguaLArenaNameLevelInvariant
  AguaLArenaExprObservation AguaLArenaExprPhysical AguaLArenaPairFields
  AguaLArenaUniverseListPhysical AguaLFrontStringExprObserved
  AguaLPendingPromoteCopy AguaLPendingGraphState AguaLPendingGraphPromote
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaStoreReadFrame
  AguaLArenaReadFrameStores AguaLArenaFingerprintGrowth AguaLArenaNameGraph
  AguaLArenaNameStores AguaLArenaNamePhysical AguaLArenaNameStoreObservation
  AguaLArenaNameStringRecord AguaLArenaNameStringRelation AguaLArenaNameNumberRelation
  AguaLArenaNameLiveSliceFrame AguaLArenaNameLevelInvariant
  AguaLArenaExprObservation AguaLArenaExprPhysical AguaLArenaPairFields
  AguaLArenaUniverseListPhysical AguaLFrontStringExprObserved
  AguaLPendingPromoteCopy AguaLPendingGraphState AguaLPendingGraphPromote.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPromoteSlices.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram invoke exec W U.

Section Move.
Variables m t : mem.
Hypothesis F : Protected m t.

Lemma names g : SafeRows CStr 1 2 m -> NameStores g m -> NameStores g t.
Proof.
  intros Safe [_ [Anon [Str Num]]]. apply name_stores_join.
  - eapply read_framed_nullary_store; [exact (stores CAnon m t F)|exact Anon].
  - unfold NameStringStore,FingerprintStore in *.
    eapply read_framed_store_live.
    + exact (stores CStr m t F).
    + intros u i key Tier Inside Record.
      unfold NameStringConsRecord,NameStringRecord.
      rewrite !(field_copy CStr m t u i _ F),(bytes_safe m t _ _ F (Safe u i Tier Inside)).
      exact Record.
    + intros u i. unfold nameStringStoredHash. exact (field_copy CStr m t u i (W 3) F).
    + intros u i key Key. unfold nameStringStoredHash in *.
      rewrite (field_copy CStr m t u i (W 3) F). exact Key.
    + exact Str.
  - eapply read_framed_store; [exact (stores CNum m t F)| | | |exact Num].
    + intros u i key. unfold NameNumberRecord.
      rewrite !(field_copy CNum m t u i _ F). auto.
    + intros u i. unfold nameNumberHash. rewrite !(field_copy CNum m t u i _ F). reflexivity.
    + intros u i key. unfold nameNumberHash. rewrite !(field_copy CNum m t u i _ F). auto.
Qed.

Lemma lists g : SafeRows CLevels 0 1 m -> UniverseListsObserved g m -> UniverseListsObserved g t.
Proof.
  intros Safe [Flag [Low High]]. pose proof (stores CLevels m t F) as R.
  assert (Tier : forall rows u, U u < 2 -> UniverseListTierObserved rows m u ->
    UniverseListTierObserved rows t u).
  { intros rows u Small [Count Fields]. constructor.
    - rewrite (read_frame_count _ _ _ R u Small). exact Count.
    - intros i key Row. unfold universeListRecord.
      assert (Inside : U i < U (count (constructorSchema CLevels) m u)).
      { rewrite Count. pose proof (U_range i).
        assert (Found : (Z.to_nat (U i) < List.length (nodes rows))%nat).
        { apply nth_error_Some. rewrite Row. discriminate. }
        lia. }
      rewrite !(field_copy CLevels m t u i _ F),(words_safe m t _ _ F (Safe u i Small Inside)).
      exact (Fields i key Row). }
  split.
  - rewrite (read_frame_open _ _ _ R). exact Flag.
  - exact (conj (Tier _ (W 0) eq_refl Low) (Tier _ (W 1) eq_refl High)).
Qed.

Lemma literal u i : SafeRows CLit 1 2 m ->
  U u < 2 -> U i < U (count (constructorSchema CLit) m u) ->
  physicalExprLiteral t u i = physicalExprLiteral m u i.
Proof.
  intros Safe Small Inside. unfold physicalExprLiteral. rewrite !(field_copy CLit m t u i _ F).
  pose proof (Safe u i Small Inside) as Here.
  rewrite !expr_pool_words_agree,(words_safe m t _ _ F Here),(bytes_safe m t _ _ F Here).
  reflexivity.
Qed.

Lemma fields c u i : SafeRows CLit 1 2 m ->
  U u < 2 -> U i < U (count (constructorSchema c) m u) ->
  exprRecordFields c t u i = exprRecordFields c m u i.
Proof.
  intros Safe Small Inside. destruct c; cbn [exprRecordFields].
  all: unfold packedFieldLow,packedFieldHigh; repeat rewrite (field_copy _ m t u i _ F); try reflexivity.
  now rewrite (literal _ _ Safe Small Inside).
Qed.

Lemma rows A tab c make u : SafeRows CLit 1 2 m -> U u < 2 ->
  ExprRowsObserved A tab c make m u -> ExprRowsObserved A tab c make t u.
Proof.
  intros Safe Small [Count Fields]. split.
  - rewrite (read_frame_count _ _ _ (stores c m t F) u Small). exact Count.
  - intros i key Row. rewrite (fields c u i Safe Small); [apply Fields; exact Row|].
    rewrite Count. assert (Inside : (Z.to_nat (U i) < List.length (nodes tab))%nat).
    { apply nth_error_Some. rewrite Row. discriminate. }
    pose proof (U_range i). lia.
Qed.

Lemma tier tab u : SafeRows CLit 1 2 m -> U u < 2 ->
  ExprTierObserved tab m u -> ExprTierObserved tab t u.
Proof.
  intros Safe Small Before. constructor.
  all: apply rows; [exact Safe|exact Small|].
  - exact (expr_bvars tab m u Before).
  - exact (expr_fvars tab m u Before).
  - exact (expr_sorts tab m u Before).
  - exact (expr_consts tab m u Before).
  - exact (expr_apps tab m u Before).
  - exact (expr_lams tab m u Before).
  - exact (expr_foralls tab m u Before).
  - exact (expr_lets tab m u Before).
  - exact (expr_lits tab m u Before).
  - exact (expr_projs tab m u Before).
Qed.

Lemma expressions g : SafeRows CLit 1 2 m -> ExprObserved g m -> ExprObserved g t.
Proof.
  intros Safe [Flag [Low High]]. split.
  - rewrite (read_frame_open _ _ _ (stores CLit _ _ F)). exact Flag.
  - exact (conj (tier _ (W 0) Safe eq_refl Low) (tier _ (W 1) Safe eq_refl High)).
Qed.

Lemma preserve y : Needed m -> Observed y m -> Observed y t.
Proof.
  intros [_ [Str [Lit Us]]] [[Names Levels Inv] [Lists Expr]]. split.
  - constructor.
    + exact (names _ Str Names).
    + apply (level_stores_read_frame (lg y) m t); [intro c; exact (stores c m t F)| | | |exact Levels].
      all: intro u; apply (arrays _ _ F); intro E; apply (f_equal arr) in E; discriminate.
    + exact Inv.
  - exact (conj (lists _ Us Lists) (expressions _ Lit Expr)).
Qed.
End Move.

Theorem copy x k s o n vs t : Needed (heap s) ->
  invoke P (exec P k) "pool_copy0" [o;n] s = Ok (vs,t) ->
  Opened x (heap s) -> Opened x (heap t).
Proof.
  intros Safe Call (y & Seen & Rest). exists y. split; [|exact Rest].
  exact (preserve _ _ (copied _ _ _ _ _ _ (proj1 Safe) Call) _ Safe Seen).
Qed.

End AguaLPendingPromoteSlices.
