(** Extend logical row observations using only actual count and field
    changes. No assumption is made about lookup slots or derived columns.
    Here extension refers to the table nodes consumed by the expression
    and level-list views. *)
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
  AguaLArenaSlots AguaLArenaLiteralPoolBounded AguaLArenaUniverseListPoolBounded AguaLArenaTypedNameInternTables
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
  AguaLArenaSlots AguaLArenaLiteralPoolBounded AguaLArenaUniverseListPoolBounded AguaLArenaTypedNameInternTables.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinRows.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque W U add.
Definition Rows A k (rows:table A (handle k) word) c (read : mem -> word -> A -> Prop) m :=
  size c m = Z.of_nat (List.length (nodes rows)) /\
  forall i a, nth_error (nodes rows) (Z.to_nat (U i)) = Some a -> read m i a.

Theorem grow A k rows c read m t vs :
  Added c m t vs -> Rows A k rows c read m ->
  (forall i a, U i < size c m -> read m i a -> read t i a) ->
  (exists a, read t (count (constructorSchema c) m (W 0)) a) ->
  exists later, Rows A k later c read t /\ NodesExtend A (handle k) word rows later.
Proof.
  intros Add [Count Old] Keep [fresh Value].
  assert (Preserve : forall i a, nth_error (nodes rows) (Z.to_nat (U i)) = Some a ->
    read t i a).
  { intros i a At. apply Keep; [|exact (Old _ _ At)].
    assert (Inside : (Z.to_nat (U i) < List.length (nodes rows))%nat)
      by (apply nth_error_Some; rewrite At; discriminate).
    pose proof (U_range i). lia. }
  destruct (length_change _ _ _ _ Add) as [Same|Longer].
  - exists rows. split; [exact (conj (eq_trans Same Count) Preserve)|apply nodes_extend_refl].
  - exists (@Table A (handle k) word (List.app (nodes rows) [fresh]) [] []).
    split; [split|].
    + cbn [nodes]. rewrite List.app_length. cbn [List.length]. lia.
    + intros i a At. cbn [nodes] in At. rewrite n_nth_error_append_one in At.
      destruct (Nat.eqb (Z.to_nat (U i)) (List.length (nodes rows))) eqn:E;
        [|exact (Preserve _ _ At)].
      injection At as Key. subst a. apply Nat.eqb_eq in E.
      assert (Same : i = count (constructorSchema c) m (W 0)).
      { apply U_injective. unfold size in Count. pose proof (U_range i). lia. }
      subst i. exact Value.
    + intros j a At. cbn [nodes]. rewrite nth_error_app1; [exact At|].
      apply nth_error_Some. rewrite At. discriminate.
Qed.

Definition Old c m t u i := forall f, U f < U (recordWidth (constructorSchema c)) ->
  field (constructorSchema c) t u i f = field (constructorSchema c) m u i f.

Lemma read c m t u i :
  (forall address, poolRead t address = poolRead m address) ->
  Old c m t u i ->
  exprRecordFields c t u i = exprRecordFields c m u i.
Proof.
  intros Pool Fields.
  destruct c; cbn [exprRecordFields]; try reflexivity;
    unfold packedFieldLow,packedFieldHigh;
    repeat rewrite Fields by reflexivity; try reflexivity.
  unfold physicalExprLiteral. repeat rewrite Fields by reflexivity.
  rewrite (expr_pool_words_read_frame _ _ Pool),(expr_pool_bytes_read_frame _ _ Pool).
  reflexivity.
Qed.

Lemma scratch A rows d make c m t vs :
  Footprint c m t -> Added c m t vs ->
  ExprRowsObserved A rows d make m (W 1) -> ExprRowsObserved A rows d make t (W 1).
Proof.
  intros F Add Before. pose proof (pool_words _ _ _ F) as Pool.
  destruct (cases c d) as [Same|Different].
  - subst d. destruct Before as [Count Fields]. split.
    + rewrite (scratch_count _ _ _ _ Add). exact Count.
    + intros i a At. rewrite (read c m t (W 1) i Pool).
      * exact (Fields _ _ At).
      * intros f _. exact (scratch_fields _ _ _ _ Add i f).
  - exact (expr_rows_read_frame A rows d make m t (W 1) eq_refl
      (other _ _ _ _ F Different) Pool Before).
Qed.

Lemma persistent A rows d make c m t vs :
  Footprint c m t -> Added c m t vs ->
  ExprRowsObserved A rows d make m (W 0) ->
  (c = d -> exists a,
    exprRecordFields d t (W 0) (count (constructorSchema d) m (W 0)) = Some (make a)) ->
  exists later, ExprRowsObserved A later d make t (W 0) /\
    NodesExtend A (handle ExprKind) word rows later.
Proof.
  intros F Add Before Fresh. pose proof (pool_words _ _ _ F) as Pool.
  destruct (cases c d) as [Same|Different].
  - subst d.
    refine (grow A ExprKind rows c
      (fun b i a => exprRecordFields c b (W 0) i = Some (make a)) m t vs
      Add Before _ (Fresh eq_refl)).
    intros i a Live At. rewrite (read c m t (W 0) i Pool); [exact At|].
    intros f Width. exact (original _ _ _ _ Add i f Live Width).
  - exists rows. split; [|apply nodes_extend_refl].
    exact (expr_rows_read_frame A rows d make m t (W 0) eq_refl
      (other _ _ _ _ F Different) Pool Before).
Qed.

Lemma literal m t tail :
  Added CLit m t (written CLit tail) ->
  exists a, exprRecordFields CLit t (W 0) (count (constructorSchema CLit) m (W 0)) =
    Some (NodeLit a).
Proof.
  intro Add.
  assert (Zero : field (constructorSchema CLit) t (W 0)
    (count (constructorSchema CLit) m (W 0)) (W 0) = W 0)
    by exact (fresh _ _ _ _ Add (W 0) eq_refl).
  cbn [exprRecordFields]. unfold physicalExprLiteral.
  rewrite Zero,X64Words.eqb_refl. eexists. reflexivity.
Qed.

End AguaLPendingPinRows.
Print Assumptions AguaLPendingPinRows.grow
  AguaLPendingPinRows.read
  AguaLPendingPinRows.scratch
  AguaLPendingPinRows.persistent
  AguaLPendingPinRows.literal.
