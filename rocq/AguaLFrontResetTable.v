(** A zero dense prefix and an empty sparse map describe the empty source-ID
    table even when every old dense and sparse payload remains allocated. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaSlots AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaMemoLayout
 AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation AguaLFrontIdSparseRelation
 AguaLFrontTableRelation AguaLFrontSourceIds.
Import ListNotations X64Words AguaLArenaSlots AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaMemoLayout
 AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation AguaLFrontIdSparseRelation
 AguaLFrontTableRelation AguaLFrontSourceIds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontResetTable.
Theorem front_reset_empty_table array counter schema m:
 Z.of_nat(List.length(words m(tier0 array)))<2^63->
 U counter<Z.of_nat(List.length(words m(tier0 1)))->
 readWord m(tier0 1)counter=W 0->
 FrontSparseRelation schema m(fun _=>None)->
 FrontSourceTable array counter schema m[].
Proof.
 intros Size Control Zero Sparse;constructor;try assumption.
 - rewrite Zero,zero_unsigned;lia.
 - intros i Inside;rewrite Zero,zero_unsigned in Inside;pose proof(U_range i);lia.
 - exists(fun _=>None);split;[exact Sparse|reflexivity].
Qed.
Theorem front_reset_memo_store_frame schema m i value:
 memoArray schema<>1%nat->i<>memoControl schema->
 MemoFrame schema m(set64 m(tier0 1)i value).
Proof.
 intros Array Control;split.
 - apply words_set64_other;intro Same;apply(f_equal arr)in Same;cbn[arr tier0]in Same;congruence.
 - split;[apply read_word_set64_index;exact Control|apply size_set64].
Qed.
Theorem front_reset_sparse_store_frame schema m table i value:
 memoArray schema<>1%nat->i<>memoControl schema->
 FrontSparseRelation schema m table->FrontSparseRelation schema(set64 m(tier0 1)i value)table.
Proof.
 intros Array Control Relation;eapply memo_frame_relation;
 [apply front_reset_memo_store_frame;assumption|intros w v Value;exact Value|exact Relation].
Qed.
End AguaLFrontResetTable.
Print Assumptions AguaLFrontResetTable.front_reset_empty_table.
