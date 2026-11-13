(** Concrete constructor footprints preserve each other complete level store,
    including hash reachability and the separate hasParam columns. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaColumns AguaLArenaColumnAppend AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedStore
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaColumns AguaLArenaColumnAppend AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedStore
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation.
Unset Implicit Arguments.
Module AguaLArenaProtectedLevelStores.
Local Opaque U W.
Theorem protected_level_nullary c m mf on persistent scratch : c<>CZero -> ConstructorFrame c m mf ->
  NullaryStore unit word LevelKind (constructorSchema CZero) m on persistent scratch ->
  NullaryStore unit word LevelKind (constructorSchema CZero) mf on persistent scratch.
Proof.
  intros Different Frame Rel; eapply protected_store;
    [exact Different|exact Frame|intros;exact I|intros;reflexivity|intros;assumption|exact Rel].
Qed.
Theorem protected_word_store D k c d hash m mf on persistent scratch : c<>d -> ConstructorFrame c m mf ->
  WordStore D k (constructorSchema d) hash m on persistent scratch ->
  WordStore D k (constructorSchema d) hash mf on persistent scratch.
Proof.
  intros Different Frame Rel; eapply protected_store; [exact Different|exact Frame| | | |exact Rel].
  - intros t i key; rewrite (protected_constructor_field c d m mf t i _ Different Frame); auto.
  - intros t i; rewrite (protected_constructor_field c d m mf t i _ Different Frame); reflexivity.
  - intros t i key; rewrite (protected_constructor_field c d m mf t i _ Different Frame); auto.
Qed.
Theorem protected_packed_store D k c d hash m mf on persistent scratch : c<>d -> ConstructorFrame c m mf ->
  PairStore D k (constructorSchema d) (packedFieldLow (constructorSchema d)) (packedFieldHigh (constructorSchema d)) hash m on persistent scratch ->
  PairStore D k (constructorSchema d) (packedFieldLow (constructorSchema d)) (packedFieldHigh (constructorSchema d)) hash mf on persistent scratch.
Proof.
  intros Different Frame Rel; eapply protected_store; [exact Different|exact Frame| | | |exact Rel].
  - intros t i key; unfold packedFieldLow,packedFieldHigh;
      rewrite (protected_constructor_field c d m mf t i _ Different Frame); auto.
  - intros t i; unfold packedFieldLow,packedFieldHigh;
      rewrite (protected_constructor_field c d m mf t i _ Different Frame); reflexivity.
  - intros t i key; unfold packedFieldLow,packedFieldHigh;
      rewrite (protected_constructor_field c d m mf t i _ Different Frame); auto.
Qed.
Theorem protected_derived_column A I D fallback c col f m mf t tb :
  col<>1%nat -> col<>recordArray (constructorSchema c) -> col<>slotArray (constructorSchema c) ->
  ConstructorFrame c m mf -> ColumnRelation A I D fallback col f m t tb -> ColumnRelation A I D fallback col f mf t tb.
Proof.
  intros C R S Frame; apply column_observe.
  apply (frame_arrays _ _ _ _ _ Frame); cbn [arr tierA]; try assumption.
  intro E; apply (f_equal arr) in E; cbn [arr tierA tier0] in E; contradiction.
Qed.
Theorem protected_word_column D k c d col fallback f hash m mf on persistent scratch :
  c<>d -> col<>1%nat -> col<>recordArray (constructorSchema c) -> col<>slotArray (constructorSchema c) ->
  ConstructorFrame c m mf -> WordColumnStore D k (constructorSchema d) col fallback f hash m on persistent scratch ->
  WordColumnStore D k (constructorSchema d) col fallback f hash mf on persistent scratch.
Proof.
  intros Different C R S Frame [Store [P Q]]; split.
  - eapply protected_word_store; eassumption.
  - split; eapply protected_derived_column; eassumption.
Qed.
Theorem protected_packed_column D k c d col fallback f hash m mf on persistent scratch :
  c<>d -> col<>1%nat -> col<>recordArray (constructorSchema c) -> col<>slotArray (constructorSchema c) ->
  ConstructorFrame c m mf -> PackedColumnStore D k (constructorSchema d) col fallback f hash m on persistent scratch ->
  PackedColumnStore D k (constructorSchema d) col fallback f hash mf on persistent scratch.
Proof.
  intros Different C R S Frame [Store [P Q]]; split.
  - eapply protected_packed_store; eassumption.
  - split; eapply protected_derived_column; eassumption.
Qed.
Print Assumptions protected_word_column.
Print Assumptions protected_packed_column.
End AguaLArenaProtectedLevelStores.
