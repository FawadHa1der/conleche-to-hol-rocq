(** Exact logical consequences of the actual dense append: the new handle
    is readable, all other IDs remain unchanged, and the prefix is advanced. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLHeapWrites AguaLArenaMemory AguaLFrontDense AguaLFrontIdPut.
Import ListNotations X64Words AguaLHeapWrites AguaLArenaMemory AguaLFrontDense AguaLFrontIdPut AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIdBinding.
Local Opaque U W.
Lemma front_dense_control_frame m array counter value i : array<>1%nat ->
  frontDenseRead (set64 m (tier0 1) counter value) array i=frontDenseRead m array i.
Proof.
  intro Other;unfold frontDenseRead;rewrite read_word_set64_other;[reflexivity|].
  intro Equal;apply (f_equal arr) in Equal;exact (Other Equal).
Qed.
Theorem front_id_append_read m array counter i value : array<>1%nat -> U value<4294967296 ->
  (U i/2 <? Z.of_nat (List.length (words m (tier0 array))))=true ->
  frontDenseRead (frontIdAppend m array counter i value) array i=value.
Proof.
  intros Other Fits Bound;unfold frontIdAppend;rewrite front_dense_control_frame by exact Other.
  apply front_dense_write_handle;[exact Fits|unfold bound;rewrite half_index_unsigned;exact Bound].
Qed.
Theorem front_id_append_other m array counter i value j : array<>1%nat -> i<>j ->
  frontDenseRead (frontIdAppend m array counter i value) array j=frontDenseRead m array j.
Proof.
  intros Other Different;unfold frontIdAppend;rewrite front_dense_control_frame by exact Other;
    apply front_dense_write_other;exact Different.
Qed.
Theorem front_id_append_prefix m array counter i value :
  bound counter (words (set32 m (tier0 array) i value) (tier0 1))=true ->
  readWord (frontIdAppend m array counter i value) (tier0 1) counter=add i (W 1).
Proof.
  intro Bound;unfold frontIdAppend;rewrite read_word_set64,tierEq_self,X64Words.eqb_refl,Bound;reflexivity.
Qed.
Print Assumptions front_id_append_read.
Print Assumptions front_id_append_other.
Print Assumptions front_id_append_prefix.
End AguaLFrontIdBinding.
