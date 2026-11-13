(** Dense ID writes and prefix-counter writes preserve the disjoint sparse
    memo and its complete map, including already bound entries. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaMemoLayout AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation AguaLFrontIdSparseRelation.
Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaMemoLayout AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation AguaLFrontIdSparseRelation.
Unset Implicit Arguments.
Module AguaLFrontTableWriteFrame.
Lemma front_half_size m array i value a : List.length (words (set32 m (tier0 array) i value) a)=List.length (words m a).
Proof. unfold set32;apply size_set64. Qed.
Lemma front_half_control m array i value counter : array<>1%nat ->
  readWord (set32 m (tier0 array) i value) (tier0 1) counter=readWord m (tier0 1) counter.
Proof. intro Other;unfold set32;apply read_word_set64_other;intro Equal;apply (f_equal arr) in Equal;cbn [arr tier0] in Equal;congruence. Qed.
Theorem front_half_memo_frame schema m array i value : array<>1%nat -> memoArray schema<>array ->
  MemoFrame schema m (set32 m (tier0 array) i value).
Proof.
  intros Ctl Array;split.
  - unfold set32;apply words_set64_other;intro Equal;apply (f_equal arr) in Equal;exact (Array Equal).
  - split;[apply front_half_control;exact Ctl|apply front_half_size].
Qed.
Theorem front_counter_memo_frame schema m counter value : memoArray schema<>1%nat -> memoControl schema<>counter ->
  MemoFrame schema m (set64 m (tier0 1) counter value).
Proof.
  intros Array Control;split.
  - apply words_set64_other;intro Equal;apply (f_equal arr) in Equal;exact (Array Equal).
  - split;[apply read_word_set64_index;congruence|apply size_set64].
Qed.
Theorem front_sparse_framed schema m final sparse : MemoFrame schema m final ->
  FrontSparseRelation schema m sparse -> FrontSparseRelation schema final sparse.
Proof. intro Frame;apply memo_frame_relation;[exact Frame|intros w v Value;exact Value]. Qed.
Print Assumptions front_sparse_framed.
End AguaLFrontTableWriteFrame.
