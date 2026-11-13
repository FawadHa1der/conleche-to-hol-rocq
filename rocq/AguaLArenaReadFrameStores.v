(** Read-based observations preserve every hash-cons obligation and metadata
    column of a level store. These are applied after separate column writes. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaStoreReadFrame
  AguaLArenaColumns AguaLArenaColumnAppend AguaLArenaNullaryAppend AguaLArenaWordAppend
  AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation AguaLArenaSchemas AguaLArenaNameStores AguaLArenaNameStoreObservation AguaLArenaNamePhysical AguaLArenaNameStringRecord AguaLArenaNameStringRelation AguaLArenaNameNumberRelation AguaLArenaNamePoolBytes AguaLArenaLevelStores AguaLArenaLevelGraph AguaLArenaNameLevelState.
Import X64Words AguaL AguaLArenaSchema AguaLArenaStoreReadFrame AguaLArenaColumns AguaLArenaColumnAppend
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation AguaLArenaSchemas AguaLArenaNameStores AguaLArenaNameStoreObservation AguaLArenaNamePhysical AguaLArenaNameStringRecord AguaLArenaNameStringRelation AguaLArenaNameNumberRelation AguaLArenaNamePoolBytes AguaLArenaLevelStores AguaLArenaLevelGraph AguaLArenaNameLevelState.
Unset Implicit Arguments.
Module AguaLArenaReadFrameStores.
Theorem read_framed_nullary_store A D k schema m mf on persistent scratch : StoreReadFrame schema m mf ->
  NullaryStore A D k schema m on persistent scratch -> NullaryStore A D k schema mf on persistent scratch.
Proof. intros Obs Store; eapply read_framed_store; [exact Obs|intros;exact I|intros;reflexivity|intros;assumption|exact Store]. Qed.
Theorem read_framed_word_store D k schema hash m mf on persistent scratch : StoreReadFrame schema m mf ->
  WordStore D k schema hash m on persistent scratch -> WordStore D k schema hash mf on persistent scratch.
Proof.
  intros Obs Store; eapply read_framed_store; [exact Obs| | | |exact Store].
  - intros t i key; rewrite (read_framed_field schema m mf t i _ Obs); auto.
  - intros t i; rewrite (read_framed_field schema m mf t i _ Obs); reflexivity.
  - intros t i key; rewrite (read_framed_field schema m mf t i _ Obs); auto.
Qed.
Theorem read_framed_packed_store D k schema hash m mf on persistent scratch : StoreReadFrame schema m mf ->
  PairStore D k schema (packedFieldLow schema) (packedFieldHigh schema) hash m on persistent scratch ->
  PairStore D k schema (packedFieldLow schema) (packedFieldHigh schema) hash mf on persistent scratch.
Proof.
  intros Obs Store; eapply read_framed_store; [exact Obs| | | |exact Store].
  - intros t i key; unfold packedFieldLow,packedFieldHigh; rewrite (read_framed_field schema m mf t i _ Obs); auto.
  - intros t i; unfold packedFieldLow,packedFieldHigh; rewrite (read_framed_field schema m mf t i _ Obs); reflexivity.
  - intros t i key; unfold packedFieldLow,packedFieldHigh; rewrite (read_framed_field schema m mf t i _ Obs); auto.
Qed.
Theorem read_framed_word_column D k schema col fallback f hash m mf on persistent scratch :
  StoreReadFrame schema m mf -> (forall t,words mf (tierA col t)=words m (tierA col t)) ->
  WordColumnStore D k schema col fallback f hash m on persistent scratch ->
  WordColumnStore D k schema col fallback f hash mf on persistent scratch.
Proof.
  intros Obs Column [Store [P S]]; split; [eapply read_framed_word_store; eassumption|].
  split; eapply column_observe; [apply Column|exact P|apply Column|exact S].
Qed.
Theorem read_framed_packed_column D k schema col fallback f hash m mf on persistent scratch :
  StoreReadFrame schema m mf -> (forall t,words mf (tierA col t)=words m (tierA col t)) ->
  PackedColumnStore D k schema col fallback f hash m on persistent scratch ->
  PackedColumnStore D k schema col fallback f hash mf on persistent scratch.
Proof.
  intros Obs Column [Store [P S]]; split; [eapply read_framed_packed_store; eassumption|].
  split; eapply column_observe; [apply Column|exact P|apply Column|exact S].
Qed.
Theorem name_stores_read_frame graph m mf :
  StoreReadFrame (constructorSchema CAnon) m mf ->
  StoreReadFrame (constructorSchema CStr) m mf ->
  StoreReadFrame (constructorSchema CNum) m mf ->
  words mf (Tiered 0 false)=words m (Tiered 0 false) ->
  words mf (Tiered 0 true)=words m (Tiered 0 true) ->
  NameStores graph m -> NameStores graph mf.
Proof.
  intros A S N Low High [_ [Anon [Str Num]]]; apply name_stores_join.
  - eapply read_framed_store; [exact A|intros;exact I|intros;reflexivity|intros;assumption|exact Anon].
  - eapply read_framed_store; [exact S| | | |exact Str].
    + intros t i key; unfold NameStringConsRecord,NameStringRecord;
        rewrite !(read_framed_field (constructorSchema CStr) m mf t i _ S),
          (name_pool_bytes_frame m mf _ _ Low High); auto.
    + intros t i; unfold nameStringStoredHash; rewrite (read_framed_field (constructorSchema CStr) m mf t i _ S); reflexivity.
    + intros t i key; unfold nameStringStoredHash; rewrite (read_framed_field (constructorSchema CStr) m mf t i _ S); auto.
  - eapply read_framed_store; [exact N| | | |exact Num].
    + intros t i key; unfold NameNumberRecord; rewrite !(read_framed_field (constructorSchema CNum) m mf t i _ N); auto.
    + intros t i; unfold nameNumberHash; rewrite !(read_framed_field (constructorSchema CNum) m mf t i _ N); reflexivity.
    + intros t i key; unfold nameNumberHash; rewrite !(read_framed_field (constructorSchema CNum) m mf t i _ N); auto.
Qed.
Theorem level_stores_read_frame graph m mf :
  (forall c,StoreReadFrame (constructorSchema c) m mf) ->
  (forall t,words mf (tierA 55 t)=words m (tierA 55 t)) ->
  (forall t,words mf (tierA 56 t)=words m (tierA 56 t)) ->
  (forall t,words mf (tierA 57 t)=words m (tierA 57 t)) ->
  LevelStores graph m -> LevelStores graph mf.
Proof.
  intros Frames Succ Max IMax [Zero [U [M [I Param]]]].
  split; [eapply read_framed_nullary_store; [apply Frames|exact Zero]|].
  split; [eapply read_framed_word_column; [apply Frames|exact Succ|exact U]|].
  split; [eapply read_framed_packed_column; [apply Frames|exact Max|exact M]|].
  split; [eapply read_framed_packed_column; [apply Frames|exact IMax|exact I]|].
  eapply read_framed_word_store; [apply Frames|exact Param].
Qed.
Theorem name_level_state_read_frame names levels m mf :
  (forall c,StoreReadFrame (constructorSchema c) m mf) ->
  words mf (Tiered 0 false)=words m (Tiered 0 false) ->
  words mf (Tiered 0 true)=words m (Tiered 0 true) ->
  (forall t,words mf (tierA 55 t)=words m (tierA 55 t)) ->
  (forall t,words mf (tierA 56 t)=words m (tierA 56 t)) ->
  (forall t,words mf (tierA 57 t)=words m (tierA 57 t)) ->
  NameLevelState names levels m -> NameLevelState names levels mf.
Proof.
  intros Frames Low High Succ Max IMax [Names Levels Built]; constructor.
  - eapply (name_stores_read_frame names m mf); [apply Frames|apply Frames|apply Frames|exact Low|exact High|exact Names].
  - eapply (level_stores_read_frame levels m mf); eassumption.
  - exact Built.
Qed.
Print Assumptions name_level_state_read_frame.
End AguaLArenaReadFrameStores.
