(** Physical disjointness of every pinned constructor store, including its
    two adjacent control counters. Derived from the actual finite schemas. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppendFrames.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppendFrames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaConstructorSeparation.
Theorem constructor_arrays_distinct c d : c<>d ->
  recordArray (constructorSchema c)<>recordArray (constructorSchema d) /\
  recordArray (constructorSchema c)<>slotArray (constructorSchema d) /\
  slotArray (constructorSchema c)<>recordArray (constructorSchema d) /\
  slotArray (constructorSchema c)<>slotArray (constructorSchema d).
Proof. destruct c,d; cbn [constructorSchema recordArray slotArray]; intuition discriminate. Qed.
Lemma constructor_counter_even c : U (countAddress (constructorSchema c)) mod 2=0.
Proof. destruct c; reflexivity. Qed.
Lemma constructor_counter_unique c d :
  U (countAddress (constructorSchema c))=U (countAddress (constructorSchema d)) -> c=d.
Proof. destruct c,d; intro Same; try reflexivity; vm_compute in Same; discriminate. Qed.
Local Opaque U W add.
Theorem constructor_counters_distinct c d t u : c<>d -> U t<2 -> U u<2 ->
  add (countAddress (constructorSchema c)) t<>add (countAddress (constructorSchema d)) u.
Proof.
  intros Different T V Same; apply (f_equal U) in Same.
  rewrite !count_address_value in Same by (try assumption; apply constructor_schema_wf).
  pose proof (Z.div_mod (U (countAddress (constructorSchema c))) 2 ltac:(lia)) as C.
  pose proof (Z.div_mod (U (countAddress (constructorSchema d))) 2 ltac:(lia)) as D.
  rewrite constructor_counter_even in C,D.
  pose proof (U_range t); pose proof (U_range u).
  assert (Equal:U (countAddress (constructorSchema c))=U (countAddress (constructorSchema d))) by lia.
  apply Different,constructor_counter_unique; exact Equal.
Qed.
Print Assumptions constructor_counters_distinct.
End AguaLArenaConstructorSeparation.
