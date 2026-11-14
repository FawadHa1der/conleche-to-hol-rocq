(** Pool appends preserve every complete level store and its hasParam columns. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaColumns AguaLArenaColumnAppend AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedStore
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation AguaLArenaLevelStores
  AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame AguaLFrontStringStoreFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaColumns AguaLArenaColumnAppend AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedStore
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation AguaLArenaLevelStores
  AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame AguaLFrontStringStoreFrame.
Unset Implicit Arguments.
Module AguaLFrontStringLevelFrame.
Local Opaque U W.
Theorem string_level_nullary m mf on persistent scratch : StringWriteFrame m mf ->
  NullaryStore unit word LevelKind (constructorSchema CZero) m on persistent scratch ->
  NullaryStore unit word LevelKind (constructorSchema CZero) mf on persistent scratch.
Proof.
  intros Frame Rel; eapply string_frame_store;
    [exact Frame|intros;exact I|intros;reflexivity|intros;assumption|exact Rel].
Qed.
Theorem string_word_store D k d hash m mf on persistent scratch : StringWriteFrame m mf ->
  WordStore D k (constructorSchema d) hash m on persistent scratch ->
  WordStore D k (constructorSchema d) hash mf on persistent scratch.
Proof.
  intros Frame Rel; eapply string_frame_store; [exact Frame| | | |exact Rel].
  - intros t i key Tier Index; rewrite (string_constructor_field d m mf t i _ Frame); auto.
  - intros t i; rewrite (string_constructor_field d m mf t i _ Frame); reflexivity.
  - intros t i key; rewrite (string_constructor_field d m mf t i _ Frame); auto.
Qed.
Theorem string_packed_store D k d hash m mf on persistent scratch : StringWriteFrame m mf ->
  PairStore D k (constructorSchema d) (packedFieldLow (constructorSchema d)) (packedFieldHigh (constructorSchema d)) hash m on persistent scratch ->
  PairStore D k (constructorSchema d) (packedFieldLow (constructorSchema d)) (packedFieldHigh (constructorSchema d)) hash mf on persistent scratch.
Proof.
  intros Frame Rel; eapply string_frame_store; [exact Frame| | | |exact Rel].
  - intros t i key Tier Index; unfold packedFieldLow,packedFieldHigh;
      rewrite (string_constructor_field d m mf t i _ Frame); auto.
  - intros t i; unfold packedFieldLow,packedFieldHigh;
      rewrite (string_constructor_field d m mf t i _ Frame); reflexivity.
  - intros t i key; unfold packedFieldLow,packedFieldHigh;
      rewrite (string_constructor_field d m mf t i _ Frame); auto.
Qed.
Theorem string_derived_column A I D fallback col f m mf t tb :
  col<>1%nat -> col<>0%nat ->
  StringWriteFrame m mf -> ColumnRelation A I D fallback col f m t tb -> ColumnRelation A I D fallback col f mf t tb.
Proof.
  intros C R Frame; apply column_observe.
  apply (string_frame_arrays _ _ Frame); cbn [arr tierA]; try assumption.
  intro E; apply (f_equal arr) in E; cbn [arr tierA tier0] in E; contradiction.
Qed.
Theorem string_word_column D k d col fallback f hash m mf on persistent scratch :
  col<>1%nat -> col<>0%nat ->
  StringWriteFrame m mf -> WordColumnStore D k (constructorSchema d) col fallback f hash m on persistent scratch ->
  WordColumnStore D k (constructorSchema d) col fallback f hash mf on persistent scratch.
Proof.
  intros C R Frame [Store [P Q]]; split.
  - eapply string_word_store; eassumption.
  - split; eapply string_derived_column; eassumption.
Qed.
Theorem string_packed_column D k d col fallback f hash m mf on persistent scratch :
  col<>1%nat -> col<>0%nat ->
  StringWriteFrame m mf -> PackedColumnStore D k (constructorSchema d) col fallback f hash m on persistent scratch ->
  PackedColumnStore D k (constructorSchema d) col fallback f hash mf on persistent scratch.
Proof.
  intros C R Frame [Store [P Q]]; split.
  - eapply string_packed_store; eassumption.
  - split; eapply string_derived_column; eassumption.
Qed.
Theorem string_level_stores levels m final : StringWriteFrame m final -> LevelStores levels m -> LevelStores levels final.
Proof.
  intros Frame [Zero[Succ[Max[IMax Param]]]];unfold LevelStores.
  split;[eapply string_level_nullary;eassumption|].
  split;[eapply string_word_column;[discriminate|discriminate|exact Frame|exact Succ]|].
  split;[eapply string_packed_column;[discriminate|discriminate|exact Frame|exact Max]|].
  split;[eapply string_packed_column;[discriminate|discriminate|exact Frame|exact IMax]|].
  eapply string_word_store;eassumption.
Qed.
Print Assumptions string_level_stores.
End AguaLFrontStringLevelFrame.
