(** Actual writes to separate derived-column arrays preserve the complete
    word and pair stores, with all observation obligations discharged. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaSchema AguaLArenaSlots AguaLArenaTable
  AguaLArenaWordAppend AguaLArenaPackKey AguaLArenaPairFind AguaLArenaPairContracts AguaLArenaStoreObservation.
Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaSchema AguaLArenaSlots AguaLArenaTable
  AguaLArenaWordAppend AguaLArenaPackKey AguaLArenaPairFind AguaLArenaPairContracts AguaLArenaStoreObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnStore.
Theorem column_observation schema m col t i v : col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  StoreObservation schema m (set64 m (tierA col t) i v).
Proof.
  intros C R S; split.
  - apply words_set64_other; intro Eq; apply (f_equal arr) in Eq; cbn [tier0 tierA arr] in Eq; congruence.
  - intro u; split; apply words_set64_other; intro Eq; apply (f_equal arr) in Eq; cbn [tierA arr] in Eq; congruence.
Qed.
Local Opaque U W.
Theorem observed_word_store D kind schema hashKey m mf on persistent scratch : StoreObservation schema m mf ->
  WordStore D kind schema hashKey m on persistent scratch -> WordStore D kind schema hashKey mf on persistent scratch.
Proof.
  intros Obs Rel; apply observed_store with (m:=m); [exact Obs| | | |exact Rel].
  - intros t i a; rewrite (observed_field schema m mf t i (W 0) Obs); auto.
  - intros t i; rewrite (observed_field schema m mf t i (W 0) Obs); reflexivity.
  - intros t i key; rewrite (observed_field schema m mf t i (W 0) Obs); auto.
Qed.
Theorem column_word_store D kind schema hashKey m col t i v on persistent scratch :
  col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  WordStore D kind schema hashKey m on persistent scratch ->
  WordStore D kind schema hashKey (set64 m (tierA col t) i v) on persistent scratch.
Proof.
  intros C R S Rel; exact (observed_word_store D kind schema hashKey m _ on persistent scratch
    (column_observation schema m col t i v C R S) Rel).
Qed.
Theorem observed_pair_store D kind schema lo hi hashKey m mf on persistent scratch : StoreObservation schema m mf ->
  PairAccessFrame schema lo hi -> PairStore D kind schema lo hi hashKey m on persistent scratch ->
  PairStore D kind schema lo hi hashKey mf on persistent scratch.
Proof.
  intros Obs Access Rel.
  assert (Fields:forall t i,lo mf t i=lo m t i /\ hi mf t i=hi m t i).
  { intros t i; apply Access; intros f Bound; exact (observed_field schema m mf t i f Obs). }
  apply observed_store with (m:=m); [exact Obs| | | |exact Rel].
  - intros t i a; destruct (Fields t i) as [Low High]; rewrite Low,High; auto.
  - intros t i; destruct (Fields t i) as [Low High]; rewrite Low,High; reflexivity.
  - intros t i key; destruct (Fields t i) as [Low High]; rewrite Low,High; auto.
Qed.
Theorem column_pair_store D kind schema lo hi hashKey m col t i v on persistent scratch :
  col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> PairAccessFrame schema lo hi ->
  PairStore D kind schema lo hi hashKey m on persistent scratch ->
  PairStore D kind schema lo hi hashKey (set64 m (tierA col t) i v) on persistent scratch.
Proof.
  intros C R S Access Rel; exact (observed_pair_store D kind schema lo hi hashKey m _ on persistent scratch
    (column_observation schema m col t i v C R S) Access Rel).
Qed.
Print Assumptions column_word_store.
Print Assumptions column_pair_store.
End AguaLArenaColumnStore.
