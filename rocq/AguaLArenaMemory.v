(** Exact word-array reads after source stores, the common memory interface
    of the arena record, slot and counter proofs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArrayWrites AguaLBceFacts AguaLBceState.
Import ListNotations X64Words AguaL AguaLArrayWrites AguaLBceFacts AguaLBceState.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemory.
Definition readAt xs i := match nth_error xs i with Some v=>v | None=>W 0 end.
Definition readWord m a i := getD (W 0) (words m a) (U i).
Lemma getZ_word A (xs:list A) i : getZ xs (U i)=nth_error xs (Z.to_nat (U i)).
Proof.
  rewrite <-getZ_nat,Z2Nat.id; [reflexivity|exact (proj1 (U_range i))].
Qed.
Lemma read_word_nat m a i : readWord m a i=readAt (words m a) (Z.to_nat (U i)).
Proof. unfold readWord,getD,readAt; rewrite getZ_word; reflexivity. Qed.
Lemma read_setAt xs i v j : readAt (setAt xs i v) j=
  if ((Nat.eqb j i) && (Nat.ltb i (List.length xs))) then v else readAt xs j.
Proof.
  unfold readAt; rewrite nth_setAt; destruct (Nat.eqb j i) eqn:Eq; [|reflexivity].
  apply Nat.eqb_eq in Eq; subst j; destruct (nth_error xs i) as [old|] eqn:Read.
  - assert (Inside:Nat.ltb i (List.length xs)=true).
    { apply Nat.ltb_lt,nth_error_Some; rewrite Read; discriminate. }
    rewrite Inside; reflexivity.
  - assert (Outside:Nat.ltb i (List.length xs)=false).
    { apply Nat.ltb_ge,nth_error_None; exact Read. }
    rewrite Outside; reflexivity.
Qed.
Lemma word_index_eq k x : Nat.eqb (Z.to_nat (U x)) (Z.to_nat (U k))=eqb k x.
Proof.
  unfold eqb; destruct (Nat.eqb (Z.to_nat (U x)) (Z.to_nat (U k))) eqn:N;
    destruct (Z.eqb (U k) (U x)) eqn:Z; try reflexivity.
  - apply Nat.eqb_eq in N; apply Z.eqb_neq in Z.
    apply (f_equal Z.of_nat) in N; rewrite !Z2Nat.id in N by exact (proj1 (U_range _)); congruence.
  - apply Z.eqb_eq in Z; rewrite Z,Nat.eqb_refl in N; discriminate.
Qed.
Lemma word_index_bound k (xs:list word) : Nat.ltb (Z.to_nat (U k)) (List.length xs)=bound k xs.
Proof.
  unfold bound; destruct (Nat.ltb (Z.to_nat (U k)) (List.length xs)) eqn:N;
    destruct (U k<?Z.of_nat (List.length xs)) eqn:Z; try reflexivity.
  - apply Nat.ltb_lt in N; apply Z.ltb_ge in Z; pose proof (U_range k); lia.
  - apply Nat.ltb_ge in N; apply Z.ltb_lt in Z; pose proof (U_range k); lia.
Qed.
Local Opaque U W.
Theorem read_word_set64 m a b k v x : readWord (set64 m a k v) b x=
  if tierEq b a && eqb k x && bound k (words m a) then v else readWord m b x.
Proof.
  rewrite !read_word_nat; cbn [set64 words]; destruct (tierEq b a) eqn:Eq; [|reflexivity].
  apply tierEq_eq in Eq; subst b.
  rewrite setZ_nonnegative by exact (proj1 (U_range k)).
  rewrite read_setAt,word_index_eq,word_index_bound; reflexivity.
Qed.
Theorem read_word_set64_other m a b k v x : b<>a -> readWord (set64 m a k v) b x=readWord m b x.
Proof.
  intro Other; rewrite read_word_set64; destruct (tierEq b a) eqn:Eq;
    [apply tierEq_eq in Eq; contradiction|reflexivity].
Qed.
Theorem read_word_set64_index m a k v x : k<>x -> readWord (set64 m a k v) a x=readWord m a x.
Proof.
  intro Other; rewrite read_word_set64; rewrite (proj2 (eqb_false k x) Other),!andb_false_r; reflexivity.
Qed.
Print Assumptions read_word_set64.
End AguaLArenaMemory.
