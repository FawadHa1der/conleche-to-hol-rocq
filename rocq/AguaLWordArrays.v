(** Global word-array representation and separation under actual word stores.
    Array identities may coincide at a copy's source and destination; only
    distinct source arrays require disjoint concrete storage. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames AguaL
  AguaLArrayMemory AguaLArrayWrites AguaLBceFacts AguaLBceState.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  AguaLArrayMemory AguaLArrayWrites AguaLBceFacts AguaLBceState.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLWordArrays.
Definition WordArraysAt (bases : AguaL.tiered->word) h m :=
  forall a,WordsAt m (AguaL.words h a) (bases a).
Definition WordArraysFit h := forall a,8*Z.of_nat (List.length (AguaL.words h a))<=wordModulus.
Definition WordArraysSeparated (bases : AguaL.tiered->word) h :=
  forall a b,a<>b -> forall i j,
    (i<List.length (AguaL.words h a))%nat -> (j<List.length (AguaL.words h b))%nat ->
    DisjointWords (offset (bases a) (8*i)) (offset (bases b) (8*j)).
Definition wordPointer base i := W (U base+8*U i).
Lemma wordPointer_offset base i : wordPointer base i=offset base (8*Z.to_nat (U i)).
Proof. symmetry; apply offset_word_index, (proj1 (U_range i)). Qed.
Lemma arrays_fit_set64 h a i v : WordArraysFit h -> WordArraysFit (AguaL.set64 h a i v).
Proof. intros Fit b; rewrite size_set64; apply Fit. Qed.
Lemma arrays_separated_set64 bases h a i v : WordArraysSeparated bases h ->
  WordArraysSeparated bases (AguaL.set64 h a i v).
Proof. intros Sep b c Ne j k J K; rewrite size_set64 in J,K; exact (Sep b c Ne j k J K). Qed.
Theorem arrays_word_store bases h m a i v : WordArraysAt bases h m -> WordArraysFit h ->
  WordArraysSeparated bases h -> U i<Z.of_nat (List.length (AguaL.words h a)) ->
  WordArraysAt bases (AguaL.set64 h a i v) (store 8 m (wordPointer (bases a) i) (U v)).
Proof.
  intros Arrays Fit Sep Index b; cbn [AguaL.set64 AguaL.words].
  destruct (AguaL.tierEq b a) eqn:Eq.
  - apply tierEq_eq in Eq; subst b; apply word_array_write; [apply Fit|pose proof (U_range i); lia|apply Arrays].
  - intros j out E; rewrite wordPointer_offset,store_preserves_disjoint_word; [apply Arrays,E|].
    apply Sep; [intro Same; subst b; destruct a as [a hi]; unfold AguaL.tierEq in Eq;
      cbn [AguaL.arr AguaL.hi] in Eq; rewrite Nat.eqb_refl in Eq; destruct hi; discriminate| |].
    + pose proof (U_range i); lia.
    + eapply nth_bound,E.
Qed.
Print Assumptions arrays_word_store.
End AguaLWordArrays.
