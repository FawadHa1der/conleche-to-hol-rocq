(** Exact value/key observations after the individual slot stores used by
    sweep and reinsertion. Header words are protected by proved geometry. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchemaArrays
  AguaLArenaGrowUpModel AguaLArenaGrowSweepModel AguaLArenaGrowthGeometry.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaGrowUpModel
  AguaLArenaGrowSweepModel AguaLArenaGrowthGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowthReads.
Local Opaque U W add mul.
Theorem raw_value_set_value a ob n m i j v : RawLayout a ob n m -> U i<U n -> U j<U n ->
  upRead (set64 m a (rawAddress ob i) v) a ob j=if eqb i j then v else upRead m a ob j.
Proof.
  intros Layout I J; unfold upRead; fold (rawAddress ob j).
  rewrite read_word_set64,tier_eq_refl,(proj1 (raw_addresses_inside a ob n m i Layout I)),
    (proj1 (raw_address_eqb a ob n m i j Layout I J)),andb_true_r; reflexivity.
Qed.
Theorem raw_value_set_key a ob n m i j v : RawLayout a ob n m -> U i<U n -> U j<U n ->
  upRead (set64 m a (rawKeyAddress ob i) v) a ob j=upRead m a ob j.
Proof.
  intros Layout I J; unfold upRead; fold (rawAddress ob j); apply read_word_set64_index;
    exact (raw_key_not_value a ob n m i j Layout I J).
Qed.
Theorem raw_key_set_key a ob n m i j v : RawLayout a ob n m -> U i<U n -> U j<U n ->
  sweepKey a ob j (set64 m a (rawKeyAddress ob i) v)=if eqb i j then v else sweepKey a ob j m.
Proof.
  intros Layout I J; unfold sweepKey; fold (rawAddress ob j); fold (rawKeyAddress ob j).
  rewrite read_word_set64,tier_eq_refl,(proj2 (raw_addresses_inside a ob n m i Layout I)),
    (proj2 (raw_address_eqb a ob n m i j Layout I J)),andb_true_r; reflexivity.
Qed.
Theorem raw_key_set_value a ob n m i j v : RawLayout a ob n m -> U i<U n -> U j<U n ->
  sweepKey a ob j (set64 m a (rawAddress ob i) v)=sweepKey a ob j m.
Proof.
  intros Layout I J; unfold sweepKey; fold (rawAddress ob j); fold (rawKeyAddress ob j); apply read_word_set64_index.
  pose proof (raw_key_not_value a ob n m j i Layout J I); congruence.
Qed.
Theorem raw_header_set_value a ob n m i q v : RawLayout a ob n m -> U i<U n -> U q<2 ->
  readWord (set64 m a (rawAddress ob i) v) a q=readWord m a q.
Proof. intros Layout I Q; apply read_word_set64_index; exact (proj1 (raw_addresses_header a ob n m i q Layout I Q)). Qed.
Theorem raw_header_set_key a ob n m i q v : RawLayout a ob n m -> U i<U n -> U q<2 ->
  readWord (set64 m a (rawKeyAddress ob i) v) a q=readWord m a q.
Proof. intros Layout I Q; apply read_word_set64_index; exact (proj2 (raw_addresses_header a ob n m i q Layout I Q)). Qed.
Print Assumptions raw_value_set_value.
End AguaLArenaGrowthReads.
