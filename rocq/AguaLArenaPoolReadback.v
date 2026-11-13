(** Finite tagged-pool readback agrees exactly with the existing physical
    name component bytes. No external string decoder or array model is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaPool AguaLArenaNamePoolBytes.
Import ListNotations X64Words AguaLArenaPool AguaLArenaNamePoolBytes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPoolReadback.
Fixpoint poolWordsFrom n m o i := match n with
| O=>[] | Datatypes.S n=>poolRead m (add o i)::poolWordsFrom n m o (add i (W 1)) end.
Definition poolWords m o l := poolWordsFrom (Z.to_nat (U l)) m o (W 0).
Definition natWord w := Z.to_nat (U w).
Local Opaque U W.
Lemma add_word_constants a b : add (W a) (W b)=W (a+b).
Proof. apply U_injective; rewrite add_unsigned,!U_W; symmetry; apply Z.add_mod; discriminate. Qed.
Lemma add_word_nat_next j : add (W (Z.of_nat j)) (W 1)=W (Z.of_nat (Datatypes.S j)).
Proof. rewrite add_word_constants,Nat2Z.inj_succ; f_equal; lia. Qed.
Theorem pool_words_sequence n m o j :
  poolWordsFrom n m o (W (Z.of_nat j))=map (fun k=>poolRead m (add o (W (Z.of_nat k)))) (seq j n).
Proof.
  revert j; induction n as [|n IH]; intro j; [reflexivity|].
  cbn [poolWordsFrom seq map]; rewrite add_word_nat_next,IH; reflexivity.
Qed.
Theorem name_pool_bytes_words m o l : namePoolBytes m o l=map natWord (poolWords m o l).
Proof.
  unfold namePoolBytes,poolWords; change (W 0) with (W (Z.of_nat 0)); rewrite pool_words_sequence,map_map; reflexivity.
Qed.
Lemma nat_word_injective a b : natWord a=natWord b -> a=b.
Proof. intro Equal; apply U_injective; unfold natWord in Equal; pose proof (U_range a); pose proof (U_range b); lia. Qed.
Theorem nat_words_injective xs ys : map natWord xs=map natWord ys -> xs=ys.
Proof.
  revert ys; induction xs as [|x xs IH]; intros [|y ys] Equal; try discriminate; [reflexivity|].
  injection Equal as Head Tail; f_equal; [now apply nat_word_injective|now apply IH].
Qed.
Print Assumptions name_pool_bytes_words.
End AguaLArenaPoolReadback.
