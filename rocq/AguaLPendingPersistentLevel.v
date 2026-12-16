(** Equality of persistent views follows by reading the physical nodes
    in both heaps, including all three level metadata columns. No pool
    agreement or scratch-graph observation of the intermediate calls
    is needed for the persistent-child conclusion. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaPairFields AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaLevelPhysicalNodes AguaLArenaLevelScratchInvariant
  AguaLArenaHandleTagTable AguaLArenaHandleDecodedRead AguaLArenaLevelColumnCode
  AguaLArenaLevelPhysicalMetadata AguaLPendingPersistentCode AguaLPendingPersistentFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaPairFields AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaLevelPhysicalNodes AguaLArenaLevelScratchInvariant
  AguaLArenaHandleTagTable AguaLArenaHandleDecodedRead AguaLArenaLevelColumnCode
  AguaLArenaLevelPhysicalMetadata AguaLPendingPersistentCode AguaLPendingPersistentFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPersistentLevel.

Lemma count_eq m t c : Frame m t ->
  count (constructorSchema c) t (W 0) = count (constructorSchema c) m (W 0).
Proof.
  intro F. unfold count. rewrite add_zero. apply (proj1 F). destruct c; reflexivity.
Qed.
Lemma column_eq m t a i : Frame m t -> watched a = true ->
  readWord t (tierA a (W 0)) i = readWord m (tierA a (W 0)) i.
Proof.
  intros F Seen. change (readWord t (tier0 a) i = readWord m (tier0 a) i).
  unfold readWord. rewrite (proj2 F _ Seen). reflexivity.
Qed.
Lemma field_eq m t c i j : Frame m t ->
  field (constructorSchema c) t (W 0) i j = field (constructorSchema c) m (W 0) i j.
Proof. intro F. apply (column_eq _ _ _ _ F). destruct c; reflexivity. Qed.

Lemma node_eq m t g i : Frame m t ->
  physicalLevelNode t (W 0) g i = physicalLevelNode m (W 0) g i.
Proof.
  intro F. unfold physicalLevelNode,packedFieldLow,packedFieldHigh.
  pose proof (fun c => count_eq m t c F) as Counts.
  pose proof (fun c i j => field_eq m t c i j F) as Fields.
  rewrite !Counts,!Fields. reflexivity.
Qed.
Local Opaque U decode tier isWide tag index.
Lemma level_eq m t h : Frame m t -> persistent (@decode LevelKind h) = true ->
  physicalLevelView t h = physicalLevelView m h.
Proof.
  intros F P. unfold persistent in P. apply Z.eqb_eq in P.
  unfold physicalLevelView. cbv zeta.
  set (d := @decode LevelKind h) in *. clearbody d. rewrite P. rewrite (node_eq m t _ _ F). reflexivity.
Qed.
Lemma physical_metadata m t h : Frame m t -> handleTierWord h = W 0 ->
  levelHasParam arenaTagTable t h = levelHasParam arenaTagTable m h.
Proof.
  intros F Tier.
  unfold levelHasParam,levelColumnAt. cbv zeta.
  set (g := handleTagWord arenaTagTable h). clearbody g.
  set (j := handleGeneralIndex h). clearbody j.
  set (i := handleIndexWord h). clearbody i.
  rewrite Tier, X64Words.eqb_refl. cbn [orb].
  rewrite !add_zero, (proj1 F (W 14) eq_refl), (proj1 F (W 6) eq_refl),
    (proj1 F (W 10) eq_refl), (proj1 F (W 12) eq_refl),
    (column_eq m t 55 _ F eq_refl), (column_eq m t 56 _ F eq_refl),
    (column_eq m t 57 _ F eq_refl). reflexivity.
Qed.

Lemma metadata_eq m t graph h node d : Frame m t ->
  persistent (@decode LevelKind h) = true -> levelView graph h = Some (node,d) ->
  levelHasParam arenaTagTable t h = levelHasParam arenaTagTable m h.
Proof.
  intros F P View. unfold persistent in P. apply Z.eqb_eq in P.
  unfold levelView in View.
  destruct (U h <? hmodulus) eqn:Fit; [apply Z.ltb_lt in Fit|discriminate].
  destruct (isWide (@decode LevelKind h)) eqn:Shape; cbn [negb andb] in View; [discriminate|].
  destruct (narrow_decoded_read LevelKind h Fit Shape) as [_ [Tier _]]. rewrite P in Tier.
  exact (physical_metadata m t h F Tier).
Qed.

Theorem views m t graph next h :
  Frame m t -> LevelStores graph m -> LevelStores next t ->
  persistent (@decode LevelKind h) = true -> levelView next h = levelView graph h.
Proof.
  intros F Old New P. pose proof (level_eq _ _ _ F P) as Eq.
  rewrite (physical_level_view_stores _ _ _ New), (physical_level_view_stores _ _ _ Old) in Eq.
  destruct (levelView next h) as [[a b]|] eqn:After;
    destruct (levelView graph h) as [[c d]|] eqn:Before; cbn [option_map fst] in Eq;
    try discriminate Eq; try reflexivity.
  injection Eq as Same. subst c.
  pose proof (metadata_eq _ _ _ _ _ _ F P Before) as Meta.
  rewrite (level_view_metadata _ _ _ _ _ (level_stores_observed _ _ New) After),
    (level_view_metadata _ _ _ _ _ (level_stores_observed _ _ Old) Before) in Meta.
  now subst b.
Qed.
Theorem children m t graph next :
  Frame m t -> LevelStores graph m -> LevelStores next t ->
  PersistentLevelChildren graph -> PersistentLevelChildren next.
Proof.
  intros F Old New Keep h a d P At. rewrite (views _ _ _ _ _ F Old New P) in At.
  exact (Keep _ _ _ P At).
Qed.
End AguaLPendingPersistentLevel.
