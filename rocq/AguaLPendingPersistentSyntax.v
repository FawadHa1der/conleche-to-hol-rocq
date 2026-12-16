(** The only pool data needed for persistence are the old live CStr,
    CLevels and CLit slices. Pool writes outside these slices are allowed.
    A separate sufficiency lemma links this to the existing pool bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaPairFields
  AguaLArenaPool AguaLArenaPoolReadback AguaLArenaPoolPrefix AguaLArenaNamePoolBytes
  AguaLArenaNamePoolBounded AguaLArenaUniverseListPoolBounded AguaLArenaLiteralPoolBounded
  AguaLArenaNamePhysical AguaLArenaNamePhysicalView
  AguaLArenaUniverseListPhysical AguaLArenaExprPhysical
  AguaLPendingPersistentFrame AguaLPendingPersistentLevel.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaPairFields
  AguaLArenaPool AguaLArenaPoolReadback AguaLArenaPoolPrefix AguaLArenaNamePoolBytes
  AguaLArenaNamePoolBounded AguaLArenaUniverseListPoolBounded AguaLArenaLiteralPoolBounded
  AguaLArenaNamePhysical AguaLArenaNamePhysicalView
  AguaLArenaUniverseListPhysical AguaLArenaExprPhysical
  AguaLPendingPersistentFrame AguaLPendingPersistentLevel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPersistentSyntax.

Definition Slices m t c j k := forall i,
  U i < U (count (constructorSchema c) m (W 0)) ->
  let base := field (constructorSchema c) m (W 0) i (W j) in
  let size := field (constructorSchema c) m (W 0) i (W k) in
  poolWords t base size = poolWords m base size.
Definition PoolSlices m t :=
  Slices m t CStr 1 2 /\ Slices m t CLevels 0 1 /\ Slices m t CLit 1 2.
Lemma prefix m t :
  NamePoolBounded m -> UniverseListPoolBounded m -> LiteralPoolBounded m ->
  PoolPrefixAgree m t (poolTop m) -> PoolSlices m t.
Proof.
  intros N L E Pre. split; [|split]; intros i Live;
    apply (pool_words_prefix m t _ _ _ Pre).
  - exact (N (W 0) i eq_refl Live).
  - exact (L (W 0) i eq_refl Live).
  - exact (E (W 0) i eq_refl Live).
Qed.

Local Lemma literal_words m offset size :
  poolWords m offset size = exprPoolWords m offset size.
Proof.
  unfold poolWords,exprPoolWords. change (W 0) with (W (Z.of_nat 0)).
  rewrite pool_words_sequence. reflexivity.
Qed.
Local Opaque constructorSchema U decode tier isWide tag index.
Section Physical.
Variables m t : mem.
Hypothesis F : Frame m t.
Hypothesis Pool : PoolSlices m t.
Local Lemma Counts c : count (constructorSchema c) t (W 0) = count (constructorSchema c) m (W 0).
Proof. exact (count_eq _ _ _ F). Qed.
Local Lemma Fields c i j : field (constructorSchema c) t (W 0) i j = field (constructorSchema c) m (W 0) i j.
Proof. exact (field_eq _ _ _ _ _ F). Qed.
Lemma names i g : physicalNameNode t (W 0) g i = physicalNameNode m (W 0) g i.
Proof.
  unfold physicalNameNode. rewrite !Counts,!Fields.
  destruct (U i <? U (count (constructorSchema CStr) m (W 0))) eqn:Live; [|reflexivity].
  apply Z.ltb_lt in Live. rewrite !name_pool_bytes_words,(proj1 Pool i Live). reflexivity.
Qed.
Theorem name_view h : persistent (@decode NameKind h) = true ->
  physicalNameView t h = physicalNameView m h.
Proof.
  unfold persistent,physicalNameView. intro P. apply Z.eqb_eq in P.
  cbv zeta. set (d := @decode NameKind h) in *. clearbody d. rewrite P,names. reflexivity.
Qed.
Lemma lists i : physicalUniverseListRecord t (W 0) i = physicalUniverseListRecord m (W 0) i.
Proof.
  unfold physicalUniverseListRecord,universeListRecord. rewrite Counts,!Fields.
  destruct (U i <? U (count (constructorSchema CLevels) m (W 0))) eqn:Live; [|reflexivity].
  apply Z.ltb_lt in Live. now rewrite (proj1 (proj2 Pool) i Live).
Qed.
Theorem list_view h : persistent (@decode LevelsKind h) = true ->
  physicalUniverseListView t h = physicalUniverseListView m h.
Proof.
  unfold persistent,physicalUniverseListView. intro P. apply Z.eqb_eq in P.
  cbv zeta. set (d := @decode LevelsKind h) in *. clearbody d. rewrite P,lists. reflexivity.
Qed.
Lemma literal i : U i < U (count (constructorSchema CLit) m (W 0)) ->
  physicalExprLiteral t (W 0) i = physicalExprLiteral m (W 0) i.
Proof.
  intro Live. unfold physicalExprLiteral. rewrite !Fields.
  rewrite <- !literal_words,!name_pool_bytes_words,(proj2 (proj2 Pool) i Live).
  reflexivity.
Qed.
Lemma record_eq c i : physicalExprRecord c t (W 0) i = physicalExprRecord c m (W 0) i.
Proof.
  unfold physicalExprRecord. rewrite Counts.
  destruct (U i <? U (count (constructorSchema c) m (W 0))) eqn:Live; [|reflexivity].
  apply Z.ltb_lt in Live.
  destruct c; cbn [exprRecordFields]; unfold packedFieldLow,packedFieldHigh;
    repeat rewrite Fields; try reflexivity.
  now rewrite (literal i Live).
Qed.
Theorem expr_view h : persistent (@decode ExprKind h) = true ->
  physicalExprView t h = physicalExprView m h.
Proof.
  unfold persistent,physicalExprView,physicalExprNarrow. intro P. apply Z.eqb_eq in P.
  cbv zeta. set (d := @decode ExprKind h) in *. clearbody d.
  rewrite P,!record_eq. reflexivity.
Qed.
End Physical.

End AguaLPendingPersistentSyntax.
