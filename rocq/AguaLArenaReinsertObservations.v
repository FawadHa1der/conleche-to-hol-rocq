(** Exact value/key equations for all three actual reinsertion placements,
    including the displaced marked source and its retained key. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowthFrame AguaLArenaGrowthGeometry
  AguaLArenaGrowthReads AguaLArenaGrowUpModel AguaLArenaGrowSweepModel AguaLArenaReinsertPlaceModel.
Import X64Words AguaL AguaLArenaGrowthFrame AguaLArenaGrowthGeometry AguaLArenaGrowthReads
  AguaLArenaGrowUpModel AguaLArenaGrowSweepModel AguaLArenaReinsertPlaceModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertObservations.
Local Opaque U W add mul sub.
Lemma layout_store a ob n m i v : RawLayout a ob n m -> RawLayout a ob n (set64 m a i v).
Proof. intro Layout; eapply raw_layout_frame; [apply growth_frame_store|exact Layout]. Qed.
Theorem reinsert_values a ob n i j k v q m : RawLayout a ob n m -> U i<U n -> U j<U n -> U k<U n ->
  upRead (fst (reinsertPlacement a ob i j v q m)) a ob k=
  if eqb j i then (if eqb i k then v else upRead m a ob k)
  else if halfModulus<=?U (upRead m a ob j) then
    (if eqb i k then upRead m a ob j else if eqb j k then v else upRead m a ob k)
  else (if eqb i k then W 0 else if eqb j k then v else upRead m a ob k).
Proof.
  intros Layout I J K; unfold reinsertPlacement; fold (rawAddress ob i); fold (rawAddress ob j);
    fold (rawKeyAddress ob i); fold (rawKeyAddress ob j).
  destruct (eqb j i); cbn [fst]; [apply raw_value_set_value with n; assumption|].
  destruct (halfModulus<=?U (upRead m a ob j)); cbn [fst];
    repeat rewrite (raw_value_set_key a ob n) by (eauto using layout_store);
    repeat rewrite (raw_value_set_value a ob n) by (eauto using layout_store);
    repeat rewrite (raw_value_set_key a ob n) by (eauto using layout_store);
    repeat rewrite (raw_value_set_value a ob n) by (eauto using layout_store); reflexivity.
Qed.
Theorem reinsert_keys a ob n i j k v q m : RawLayout a ob n m -> U i<U n -> U j<U n -> U k<U n ->
  sweepKey a ob k (fst (reinsertPlacement a ob i j v q m))=
  if eqb j i then sweepKey a ob k m
  else if halfModulus<=?U (upRead m a ob j) then
    (if eqb i k then sweepKey a ob j m else if eqb j k then q else sweepKey a ob k m)
  else (if eqb j k then q else sweepKey a ob k m).
Proof.
  intros Layout I J K; unfold reinsertPlacement; fold (rawAddress ob i); fold (rawAddress ob j);
    fold (rawKeyAddress ob i); fold (rawKeyAddress ob j).
  destruct (eqb j i); cbn [fst]; [apply raw_key_set_value with n; assumption|].
  destruct (halfModulus<=?U (upRead m a ob j)); cbn [fst];
    repeat rewrite (raw_key_set_key a ob n) by (eauto using layout_store);
    repeat rewrite (raw_key_set_value a ob n) by (eauto using layout_store);
    repeat rewrite (raw_key_set_key a ob n) by (eauto using layout_store);
    repeat rewrite (raw_key_set_value a ob n) by (eauto using layout_store); reflexivity.
Qed.
Theorem reinsert_destination a ob n i j v q m : RawLayout a ob n m -> U i<U n -> U j<U n ->
  upRead (fst (reinsertPlacement a ob i j v q m)) a ob j=v.
Proof.
  intros Layout I J; rewrite (reinsert_values a ob n i j j v q m Layout I J J).
  destruct (eqb j i) eqn:Same.
  - apply eqb_spec in Same; subst j; rewrite eqb_refl; reflexivity.
  - apply eqb_false in Same; rewrite (proj2 (eqb_false i j)) by congruence.
    rewrite eqb_refl; destruct (halfModulus<=?U (upRead m a ob j)); reflexivity.
Qed.
Print Assumptions reinsert_values.
End AguaLArenaReinsertObservations.
