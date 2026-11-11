(** Exact local placement of the const_push level-list metadata reader. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLMapState AguaLArenaPairColumnCode
  AguaLArenaListsColumnCode AguaLArenaListsColumnMap.
Import X64Words AguaL AguaLMapSource AguaLMapState AguaLArenaPairColumnCode
  AguaLArenaListsColumnCode AguaLArenaListsColumnMap.
Unset Implicit Arguments.
Module AguaLArenaConstColumnRead.
Definition constColumnLocal n := swapLocal 1 2 (pairColumnLeft n).
Definition constColumnRead table := mapS constColumnLocal (listsColumnRead table).
Theorem const_column_local_injective : Injective constColumnLocal.
Proof.
  intros x y Equal; unfold constColumnLocal in Equal.
  apply (swap_local_injective 1 2 ltac:(discriminate)) in Equal.
  exact (pair_column_left_injective x y Equal).
Qed.
Theorem const_column_read p fuel table s r final :
  step p (exec p fuel) (constColumnRead table) s=Ok (r,final) ->
  r=Normal /\ heap final=heap s /\ locals final 6=listsHasParam table (heap s) (locals s 2) /\
  (forall j,(j<6)%nat -> locals final j=locals s j).
Proof.
  intro Run; destruct (mapped_lists_column_read p fuel constColumnLocal table s r final const_column_local_injective Run)
    as [Signal [Memory [Value Frame]]].
  split; [exact Signal|split; [exact Memory|split; [exact Value|]]].
  intros j J; exact (Frame j ltac:(change (j<>6)%nat; lia) ltac:(change (j<>7)%nat; lia)
    ltac:(change (j<>8)%nat; lia) ltac:(change (j<>9)%nat; lia)).
Qed.
Theorem const_column_then p fuel table tail s r final :
  step p (exec p fuel) (Seq (constColumnRead table) tail) s=Ok (r,final) ->
  exists mid,heap mid=heap s /\ locals mid 6=listsHasParam table (heap s) (locals s 2) /\
    (forall j,(j<6)%nat -> locals mid j=locals s j) /\ step p (exec p fuel) tail mid=Ok (r,final).
Proof.
  cbn [step]; destruct (step p (exec p fuel) (constColumnRead table) s) as [[signal mid]|err] eqn:Read;
    cbn [bind]; [|discriminate].
  destruct (const_column_read p fuel table s signal mid Read) as [Signal [Memory [Value Frame]]]; subst signal.
  cbn [bind]; intro Tail; exists mid; exact (conj Memory (conj Value (conj Frame Tail))).
Qed.
Print Assumptions const_column_then.
End AguaLArenaConstColumnRead.
