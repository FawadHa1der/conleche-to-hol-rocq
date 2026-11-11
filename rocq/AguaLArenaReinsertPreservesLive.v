(** Reinsertion never overwrites a live unmarked slot: its two write sites
    are the marked source and the probe's source/free/marked destination. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaGrowUpModel
  AguaLArenaGrowSweepModel AguaLArenaGrowthValues AguaLArenaGrowthGeometry AguaLArenaReinsertPlaceModel.
Import X64Words AguaL AguaLArenaMemory AguaLArenaGrowUpModel AguaLArenaGrowSweepModel AguaLArenaGrowthValues
  AguaLArenaGrowthGeometry AguaLArenaReinsertPlaceModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertPreservesLive.
Local Opaque U W add mul sub.
Theorem reinsert_read_other a ob i j v q m x : rawAddress ob i<>x -> rawKeyAddress ob i<>x ->
  rawAddress ob j<>x -> rawKeyAddress ob j<>x ->
  readWord (fst (reinsertPlacement a ob i j v q m)) a x=readWord m a x.
Proof.
  intros VI KI VJ KJ; unfold reinsertPlacement; fold (rawAddress ob i); fold (rawAddress ob j);
    fold (rawKeyAddress ob i); fold (rawKeyAddress ob j).
  destruct (eqb j i); cbn [fst]; [rewrite read_word_set64_index by exact VI; reflexivity|].
  destruct (halfModulus<=?U (upRead m a ob j)); cbn [fst];
    repeat rewrite read_word_set64_index by assumption; reflexivity.
Qed.
Theorem reinsert_value_other a ob n i j k v q m : RawLayout a ob n m -> U i<U n -> U j<U n -> U k<U n ->
  k<>i -> k<>j -> upRead (fst (reinsertPlacement a ob i j v q m)) a ob k=upRead m a ob k.
Proof.
  intros Layout I J K KI KJ; unfold upRead; fold (rawAddress ob k); apply reinsert_read_other.
  - intro Same; apply (proj1 (proj1 (raw_address_injective a ob n m i k Layout I K))) in Same; congruence.
  - exact (raw_key_not_value a ob n m i k Layout I K).
  - intro Same; apply (proj1 (proj1 (raw_address_injective a ob n m j k Layout J K))) in Same; congruence.
  - exact (raw_key_not_value a ob n m j k Layout J K).
Qed.
Theorem reinsert_key_other a ob n i j k v q m : RawLayout a ob n m -> U i<U n -> U j<U n -> U k<U n ->
  k<>i -> k<>j -> sweepKey a ob k (fst (reinsertPlacement a ob i j v q m))=sweepKey a ob k m.
Proof.
  intros Layout I J K KI KJ; unfold sweepKey; fold (rawAddress ob k); fold (rawKeyAddress ob k); apply reinsert_read_other.
  - pose proof (raw_key_not_value a ob n m k i Layout K I); congruence.
  - intro Same; apply (proj1 (proj2 (raw_address_injective a ob n m i k Layout I K))) in Same; congruence.
  - pose proof (raw_key_not_value a ob n m k j Layout K J); congruence.
  - intro Same; apply (proj1 (proj2 (raw_address_injective a ob n m j k Layout J K))) in Same; congruence.
Qed.
Theorem reinsert_live_preserved a ob n bt i j v q m : RawLayout a ob n m -> U i<U n -> U j<U n ->
  halfModulus<=U (upRead m a ob i) -> (j=i \/ ~LiveU bt (upRead m a ob j)) ->
  forall k,U k<U n -> LiveU bt (upRead m a ob k) ->
    upRead (fst (reinsertPlacement a ob i j v q m)) a ob k=upRead m a ob k /\
    sweepKey a ob k (fst (reinsertPlacement a ob i j v q m))=sweepKey a ob k m.
Proof.
  intros Layout I J Marked Stop k K Live.
  assert (KI:k<>i) by (intro Same; subst k; destruct Live; lia).
  assert (KJ:k<>j) by (intro Same; subst k; destruct Stop as [Same|NotLive]; [congruence|contradiction]).
  split; [apply reinsert_value_other with n|apply reinsert_key_other with n]; assumption.
Qed.
Theorem reinsert_headers a ob n i j v q m x : RawLayout a ob n m -> U i<U n -> U j<U n -> U x<2 ->
  readWord (fst (reinsertPlacement a ob i j v q m)) a x=readWord m a x.
Proof.
  intros Layout I J X; destruct (raw_addresses_header a ob n m i x Layout I X);
    destruct (raw_addresses_header a ob n m j x Layout J X); apply reinsert_read_other; assumption.
Qed.
Print Assumptions reinsert_live_preserved.
End AguaLArenaReinsertPreservesLive.
