(** Read-based observations preserve every hash-cons obligation and metadata
    column of a level store. These are applied after separate column writes. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaStoreObservation
  AguaLArenaColumns AguaLArenaColumnAppend AguaLArenaNullaryAppend AguaLArenaWordAppend
  AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation.
Import X64Words AguaL AguaLArenaSchema AguaLArenaStoreObservation AguaLArenaColumns AguaLArenaColumnAppend
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation.
Unset Implicit Arguments.
Module AguaLArenaLevelStoreObservation.
Theorem observed_nullary_store A D k schema m mf on persistent scratch : StoreObservation schema m mf ->
  NullaryStore A D k schema m on persistent scratch -> NullaryStore A D k schema mf on persistent scratch.
Proof. intros Obs Store; eapply observed_store; [exact Obs|intros;exact I|intros;reflexivity|intros;assumption|exact Store]. Qed.
Theorem observed_word_store D k schema hash m mf on persistent scratch : StoreObservation schema m mf ->
  WordStore D k schema hash m on persistent scratch -> WordStore D k schema hash mf on persistent scratch.
Proof.
  intros Obs Store; eapply observed_store; [exact Obs| | | |exact Store].
  - intros t i key; rewrite (observed_field schema m mf t i _ Obs); auto.
  - intros t i; rewrite (observed_field schema m mf t i _ Obs); reflexivity.
  - intros t i key; rewrite (observed_field schema m mf t i _ Obs); auto.
Qed.
Theorem observed_packed_store D k schema hash m mf on persistent scratch : StoreObservation schema m mf ->
  PairStore D k schema (packedFieldLow schema) (packedFieldHigh schema) hash m on persistent scratch ->
  PairStore D k schema (packedFieldLow schema) (packedFieldHigh schema) hash mf on persistent scratch.
Proof.
  intros Obs Store; eapply observed_store; [exact Obs| | | |exact Store].
  - intros t i key; unfold packedFieldLow,packedFieldHigh; rewrite (observed_field schema m mf t i _ Obs); auto.
  - intros t i; unfold packedFieldLow,packedFieldHigh; rewrite (observed_field schema m mf t i _ Obs); reflexivity.
  - intros t i key; unfold packedFieldLow,packedFieldHigh; rewrite (observed_field schema m mf t i _ Obs); auto.
Qed.
Theorem observed_word_column D k schema col fallback f hash m mf on persistent scratch :
  StoreObservation schema m mf -> (forall t,words mf (tierA col t)=words m (tierA col t)) ->
  WordColumnStore D k schema col fallback f hash m on persistent scratch ->
  WordColumnStore D k schema col fallback f hash mf on persistent scratch.
Proof.
  intros Obs Column [Store [P S]]; split; [eapply observed_word_store; eassumption|].
  split; eapply column_observe; [apply Column|exact P|apply Column|exact S].
Qed.
Theorem observed_packed_column D k schema col fallback f hash m mf on persistent scratch :
  StoreObservation schema m mf -> (forall t,words mf (tierA col t)=words m (tierA col t)) ->
  PackedColumnStore D k schema col fallback f hash m on persistent scratch ->
  PackedColumnStore D k schema col fallback f hash mf on persistent scratch.
Proof.
  intros Obs Column [Store [P S]]; split; [eapply observed_packed_store; eassumption|].
  split; eapply column_observe; [apply Column|exact P|apply Column|exact S].
Qed.
Print Assumptions observed_word_column.
Print Assumptions observed_packed_column.
End AguaLArenaLevelStoreObservation.
