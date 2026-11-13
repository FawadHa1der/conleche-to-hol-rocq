(** Primitive writes outside a frontend table preserve every physical read
    used by its dense prefix and full sparse memo invariant. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord AguaLFrontTableFrame AguaLArenaMemoLayout.
Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord AguaLFrontTableFrame AguaLArenaMemoLayout.
Unset Implicit Arguments.
Module AguaLFrontTableWrites.
Theorem front_table_frame_word array counter schema m a i v :
  arr a<>array -> arr a<>memoArray schema -> arr a<>1%nat ->
  FrontTableFrame array counter schema m (set64 m a i v).
Proof.
  intros Dense Memo Ctl;constructor.
  - apply words_set64_other;intro Same;apply (f_equal arr) in Same;apply Dense;symmetry;exact Same.
  - apply read_word_set64_other;intro Same;apply (f_equal arr) in Same;apply Ctl;symmetry;exact Same.
  - split.
    + apply words_set64_other;intro Same;apply (f_equal arr) in Same;apply Memo;symmetry;exact Same.
    + split.
      * apply read_word_set64_other;intro Same;apply (f_equal arr) in Same;apply Ctl;symmetry;exact Same.
      * apply size_set64.
Qed.
Theorem front_table_frame_half array counter schema m a i v :
  arr a<>array -> arr a<>memoArray schema -> arr a<>1%nat ->
  FrontTableFrame array counter schema m (set32 m a i v).
Proof. unfold set32;apply front_table_frame_word. Qed.
Theorem front_table_frame_control array counter schema m i v :
  array<>1%nat -> memoArray schema<>1%nat -> counter<>i -> memoControl schema<>i ->
  FrontTableFrame array counter schema m (set64 m (tier0 1) i v).
Proof.
  intros Dense Memo Counter Stamp;constructor.
  - apply words_set64_other;intro Same;apply (f_equal arr) in Same;exact (Dense Same).
  - apply read_word_set64_index;congruence.
  - split.
    + apply words_set64_other;intro Same;apply (f_equal arr) in Same;exact (Memo Same).
    + split;[apply read_word_set64_index;congruence|apply size_set64].
Qed.
Print Assumptions front_table_frame_word.
End AguaLFrontTableWrites.
