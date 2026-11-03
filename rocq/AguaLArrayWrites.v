(** Source array replacement is represented by concrete byte/word stores.
    The proof handles every element and all wrapping addresses; array-size
    bounds establish separation between distinct source elements. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames AguaL AguaLArrayMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames AguaLArrayMemory.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLArrayWrites.
Fixpoint setAt {A} (xs : list A) i v := match xs,i with
  | [],_=>[]|_::xs,O=>v::xs|x::xs,Datatypes.S i=>x::setAt xs i v end.
Lemma setAt_length A (xs : list A) i v : List.length (setAt xs i v)=List.length xs.
Proof. revert i; induction xs; intros [|i]; cbn [setAt List.length]; congruence. Qed.
Lemma setZ_nat A (xs : list A) i v : AguaL.setZ xs (Z.of_nat i) v=setAt xs i v.
Proof.
  revert i; induction xs; intros [|i]; cbn [AguaL.setZ setAt]; try reflexivity.
  rewrite Nat2Z.inj_succ.
  replace (Z.eqb (Z.succ (Z.of_nat i)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (0 <? Z.succ (Z.of_nat i)) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (Z.succ (Z.of_nat i)-1) with (Z.of_nat i) by lia; rewrite IHxs; reflexivity.
Qed.
Lemma setZ_nonnegative A (xs : list A) i v : 0<=i -> AguaL.setZ xs i v=setAt xs (Z.to_nat i) v.
Proof. intro I; rewrite <-setZ_nat,Z2Nat.id by exact I; reflexivity. Qed.
Lemma nth_setAt A (xs : list A) i v j : nth_error (setAt xs i v) j=
  if Nat.eqb j i then option_map (fun _=>v) (nth_error xs i) else nth_error xs j.
Proof.
  revert i j; induction xs as [|x xs IH]; intros [|i] [|j]; cbn [setAt nth_error Nat.eqb]; try reflexivity.
  - destruct (Nat.eqb j i); reflexivity.
  - apply IH.
Qed.
Lemma nth_setAt_cases A (xs : list A) i v j out : nth_error (setAt xs i v) j=Some out ->
  (j=i /\ out=v) \/ (j<>i /\ nth_error xs j=Some out).
Proof.
  rewrite nth_setAt; destruct (Nat.eqb j i) eqn:Eq; intro H.
  - destruct (nth_error xs i); [|discriminate]; inversion H; apply Nat.eqb_eq in Eq; auto.
  - apply Nat.eqb_neq in Eq; auto.
Qed.
Lemma nth_bound A (xs : list A) j v : nth_error xs j=Some v -> (j<List.length xs)%nat.
Proof. intro H; apply nth_error_Some; rewrite H; discriminate. Qed.
Theorem bytes_setAt m xs bp i v : Z.of_nat (List.length xs)<=wordModulus ->
  (i<List.length xs)%nat -> BytesAt m xs bp ->
  BytesAt (store 1 m (offset bp i) (UB v)) (setAt xs i v) bp.
Proof.
  intros Fit Index Array j out H; destruct (@nth_setAt_cases byte xs i v j out H) as [[Eq Value]|[Neq Old]].
  - subst j out; change (putByte m (offset bp i) (B (UB v)) (offset bp i)=Some v).
    rewrite putByte_same; f_equal; apply ofZ_unsigned.
  - change (putByte m (offset bp i) (B (UB v)) (offset bp j)=Some out).
    rewrite putByte_other; [apply Array,Old|].
    intro Eq; apply Neq; eapply offset_injective; [| |exact Eq]; pose proof (@nth_bound byte xs j out Old); lia.
Qed.
Theorem byte_array_write m xs bp i v : Z.of_nat (List.length xs)<=wordModulus ->
  0<=i<Z.of_nat (List.length xs) -> BytesAt m xs bp ->
  BytesAt (store 1 m (W (U bp+i)) (UB v)) (AguaL.setZ xs i v) bp.
Proof.
  intros Fit Index Array; rewrite setZ_nonnegative by lia.
  replace (W (U bp+i)) with (offset bp (Z.to_nat i)) by (unfold offset; rewrite Z2Nat.id by lia; reflexivity).
  apply bytes_setAt; [exact Fit|lia|exact Array].
Qed.
Theorem words_setAt m xs bp i v : 8*Z.of_nat (List.length xs)<=wordModulus ->
  (i<List.length xs)%nat -> WordsAt m xs bp ->
  WordsAt (store 8 m (offset bp (8*i)) (U v)) (setAt xs i v) bp.
Proof.
  intros Fit Index Array j out H; destruct (@nth_setAt_cases word xs i v j out H) as [[Eq Value]|[Neq Old]].
  - subst j out; apply load_store_word.
  - rewrite store_preserves_other_array_word; [apply Array,Old| | |congruence];
      pose proof (@nth_bound word xs j out Old); rewrite Nat2Z.inj_succ; lia.
Qed.
Theorem word_array_write m xs bp i v : 8*Z.of_nat (List.length xs)<=wordModulus ->
  0<=i<Z.of_nat (List.length xs) -> WordsAt m xs bp ->
  WordsAt (store 8 m (W (U bp+8*i)) (U v)) (AguaL.setZ xs i v) bp.
Proof.
  intros Fit Index Array; rewrite setZ_nonnegative by lia; rewrite <-offset_word_index by lia.
  apply words_setAt; [exact Fit|lia|exact Array].
Qed.
Theorem words_replace m m' xs bp i v : WordsAt m xs bp ->
  load 8 m' (offset bp (8*i))=Some (U v) ->
  (forall j,(j<List.length xs)%nat -> j<>i -> load 8 m' (offset bp (8*j))=load 8 m (offset bp (8*j))) ->
  WordsAt m' (setAt xs i v) bp.
Proof.
  intros Array New Other j out H; destruct (@nth_setAt_cases word xs i v j out H) as [[Eq Value]|[Neq Old]].
  - subst j out; exact New.
  - rewrite Other; [apply Array,Old|eapply nth_bound,Old|exact Neq].
Qed.
Print Assumptions byte_array_write.
Print Assumptions word_array_write.
End AguaLArrayWrites.
