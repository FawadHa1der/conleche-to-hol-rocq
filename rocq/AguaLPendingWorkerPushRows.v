(** Common physical read properties of the two push tiers. Within
    the selected table an existing record keeps its fields. The new
    literal tag is zero. Every other table follows from the footprint. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaSlots AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaExprPhysical AguaLArenaExprReadFrame AguaLArenaPool
  AguaLPendingPinPushes AguaLPendingPinWrites AguaLPendingWorkerReadback
  AguaCheckerSourceProgram AguaLPendingPinRecord AguaLPendingPinResidual
  AguaLPendingPinFootprint AguaLPendingPinUnchanged AguaLPendingPinRows
  AguaLPendingWorkerScratchRecord AguaLPendingWorkerScratchWrites.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaExprPhysical AguaLArenaExprReadFrame AguaLArenaPool
  AguaLPendingPinPushes AguaLPendingPinWrites AguaLPendingWorkerReadback.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerPushRows.
Local Notation P := AguaCheckerSourceProgram.

Module Low := AguaLPendingPinRecord.
Module High := AguaLPendingWorkerScratchRecord.
Module R := AguaLPendingPinRows.
Module F := AguaLPendingPinFootprint.
Module D := AguaLPendingPinUnchanged.

Local Opaque AguaCheckerSourceProgram invoke exec U W add.

Definition n c m u := U (count (constructorSchema c) m u).
Definition Before c m t u :=
  n c m u <= n c t u /\
  (forall i, U i < n c m u -> R.Old c m t u i).
Definition Fresh c m t u vs :=
  forall i, n c m u <= U i < n c t u ->
    field (constructorSchema c) t u i (W 0) = getD (W 0) vs 0.

Lemma append c m t u vs :
  (n c t u = n c m u \/ n c t u = n c m u + 1) ->
  (forall i f, U i < n c m u -> U f < U (recordWidth (constructorSchema c)) ->
    field (constructorSchema c) t u i f = field (constructorSchema c) m u i f) ->
  (forall f, U f < U (recordWidth (constructorSchema c)) ->
    field (constructorSchema c) t u (count (constructorSchema c) m u) f = getD (W 0) vs (U f)) ->
  Before c m t u /\ Fresh c m t u vs.
Proof.
  intros Change Old Written. split.
  - split; [lia|intros i Live f Width;exact (Old i f Live Width)].
  - intros i Live.
    assert (Equal : i = count (constructorSchema c) m u).
    { apply U_injective. change (U i = n c m u). lia. }
    subst i. rewrite Written by (destruct c;reflexivity). now rewrite AguaLArenaSlots.zero_unsigned.
Qed.

Lemma same c m t u vs :
  count (constructorSchema c) t u = count (constructorSchema c) m u ->
  (forall i f, field (constructorSchema c) t u i f = field (constructorSchema c) m u i f) ->
  Before c m t u /\ Fresh c m t u vs.
Proof.
  intros Count Fields. unfold Before,Fresh,n. rewrite Count.
  split; [split; [lia|intros i Live f Width;apply Fields]|intros;lia].
Qed.
Definition Changed c m t vs := forall u, U u < 2 -> Before c m t u /\ Fresh c m t u vs.
Lemma low c m t vs : Low.Added c m t vs -> Changed c m t vs.
Proof.
  intros [Change Old Written Count Fields] u Small. destruct (tier_small_cases _ Small) as [->| ->].
  - exact (append c m t (W 0) vs Change Old Written).
  - exact (same c m t (W 1) vs Count Fields).
Qed.
Lemma high c m t vs : High.Added c m t vs -> Changed c m t vs.
Proof.
  intros [Change Old Written Count Fields] u Small. destruct (tier_small_cases _ Small) as [->| ->].
  - exact (same c m t (W 0) vs Count Fields).
  - exact (append c m t (W 1) vs Change Old Written).
Qed.

Lemma push c k u tail s replies t :
  Covered c -> U u < 2 ->
  invoke P (exec P k) (procedure c) (u :: tail) s = Ok (replies,t) ->
  Changed c (heap s) (heap t) (written c tail).
Proof.
  intros Guard Small Run. destruct (tier_small_cases _ Small) as [->| ->].
  - exact (low c _ _ _ (AguaLPendingPinWrites.actual c k tail s replies t
      (AguaLPendingPinResidual.writes c Guard) Run)).
  - exact (high c _ _ _ (High.actual c k tail s replies t
      (AguaLPendingWorkerScratchWrites.writes c Guard) Run)).
Qed.

Definition All m t := forall c u, U u < 2 -> Before c m t u.
Lemma all_rows c m t vs : Footprint c m t -> Changed c m t vs -> All m t.
Proof.
  intros Frame New d u Small.
  destruct (F.cases c d) as [Equal|Diff].
  - subst d. exact (proj1 (New u Small)).
  - pose proof (F.other _ _ _ _ Frame Diff) as Other.
    exact (proj1 (same d m t u [] (read_frame_count _ _ _ Other u Small)
      (fun i f => read_framed_field _ _ _ u i f Other))).
Qed.

Lemma tag c m t tail : Footprint c m t -> Changed c m t (written c tail) ->
  forall u, U u < 2 -> forall i, n CLit m u <= U i < n CLit t u ->
    field (constructorSchema CLit) t u i (W 0) = W 0.
Proof.
  intros Frame New u Small i Live. destruct (F.cases c CLit) as [Equal|Diff].
  - subst c. exact (proj2 (New u Small) i Live).
  - unfold n in Live. rewrite (read_frame_count _ _ _ (F.other _ _ _ _ Frame Diff) u Small) in Live.
    lia.
Qed.

Lemma tags c m t tail :
  Footprint c m t -> Changed c m t (written c tail) -> Valid m -> Valid t.
Proof.
  intros Frame New [L H].
  assert (Each : forall u, U u < 2 -> ValidAt m u -> ValidAt t u).
  { intros u Small Old i Inside. change (U i < n CLit t u) in Inside.
    destruct (Z_lt_ge_dec (U i) (n CLit m u)) as [Live|NewIndex].
    - destruct (Old i Live) as [value Read]. exists value.
      pose proof (proj2 (all_rows _ _ _ _ Frame New CLit u Small) i Live) as Fields.
      unfold R.Old in Fields. unfold physicalExprLiteral. repeat rewrite Fields by reflexivity.
      rewrite (expr_pool_words_read_frame _ _ (D.pool_words _ _ _ Frame)),
        (expr_pool_bytes_read_frame _ _ (D.pool_words _ _ _ Frame)). exact Read.
    - unfold physicalExprLiteral.
      rewrite (tag c m t tail Frame New u Small i ltac:(lia)),X64Words.eqb_refl.
      eexists. reflexivity. }
  exact (conj (Each (W 0) eq_refl L) (Each (W 1) eq_refl H)).
Qed.
End AguaLPendingWorkerPushRows.
