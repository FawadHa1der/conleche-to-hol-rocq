(** The actual finite pool comparison tests exactly equality of the raw
    name component lists, including all unsigned word values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaPoolEquality AguaLArenaPoolReadback AguaLArenaNamePoolBytes.
Import ListNotations X64Words AguaLArenaPoolEquality AguaLArenaPoolReadback AguaLArenaNamePoolBytes.
Unset Implicit Arguments.
Module AguaLArenaPoolEqualityBytes.
Theorem pool_eq_fuel_words n m a b i : poolEqFuel n m a b i=true <-> poolWordsFrom n m a i=poolWordsFrom n m b i.
Proof.
  revert i; induction n as [|n IH]; intro i; [split; reflexivity|].
  cbn [poolEqFuel poolWordsFrom]; rewrite Bool.andb_true_iff,eqb_spec,IH.
  split; [intros [A B]; now rewrite A,B|intro E; injection E as A B; auto].
Qed.
Theorem pool_eq_bytes m a b l : poolEq m a b l (W 0)=true <-> namePoolBytes m a l=namePoolBytes m b l.
Proof.
  unfold poolEq; change (U (W 0)) with 0%Z; rewrite Z.sub_0_r,pool_eq_fuel_words.
  rewrite !name_pool_bytes_words; change (poolWords m a l=poolWords m b l <->
    map natWord (poolWords m a l)=map natWord (poolWords m b l)).
  split; [intro E; now rewrite E|apply nat_words_injective].
Qed.
Print Assumptions pool_eq_bytes.
End AguaLArenaPoolEqualityBytes.
