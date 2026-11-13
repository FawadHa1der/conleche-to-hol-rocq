(** Exact dense/frontier observations protected by every sparse update. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaGrowthFrame AguaLArenaMemoLayout
  AguaLArenaMemoFreshMemory AguaLArenaMemoFreshFrame AguaLArenaMemoGrowModel AguaLArenaMemoGrowMemoryFacts AguaLFrontDense.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaGrowthFrame AguaLArenaMemoLayout
  AguaLArenaMemoFreshMemory AguaLArenaMemoFreshFrame AguaLArenaMemoGrowModel AguaLArenaMemoGrowMemoryFacts AguaLFrontDense.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPrefixFrame.
Definition FrontPrefixFrame array counter m final :=
  List.length (words final (tier0 array))=List.length (words m (tier0 array)) /\
  List.length (words final (tier0 1))=List.length (words m (tier0 1)) /\
  readWord final (tier0 1) counter=readWord m (tier0 1) counter /\
  forall j,frontDenseRead final array j=frontDenseRead m array j.
Theorem front_prefix_frame_refl array counter m : FrontPrefixFrame array counter m m.
Proof. repeat split;reflexivity. Qed.
Theorem front_prefix_frame_trans array counter m mid final :
  FrontPrefixFrame array counter m mid -> FrontPrefixFrame array counter mid final -> FrontPrefixFrame array counter m final.
Proof. intros [A [B [C D]]] [E [F [G H]]];unfold FrontPrefixFrame;rewrite E,F,G,A,B,C;split;[reflexivity|split;[reflexivity|split;[reflexivity|intro j;rewrite H,D;reflexivity]]]. Qed.
Theorem front_prefix_growth_frame array counter schema m final : memoArray schema<>array -> memoArray schema<>1%nat ->
  GrowthFrame (tier0 (memoArray schema)) m final -> FrontPrefixFrame array counter m final.
Proof.
  intros Array Ctl Frame;unfold FrontPrefixFrame;rewrite !(growth_sizes _ _ _ Frame);split;[reflexivity|split;[reflexivity|split]].
  - unfold readWord;rewrite (growth_words _ _ _ Frame) by (intro E;apply (f_equal arr) in E;cbn [arr tier0] in E;congruence);reflexivity.
  - intro j;unfold frontDenseRead,readWord;rewrite (growth_words _ _ _ Frame) by (intro E;apply (f_equal arr) in E;cbn [arr tier0] in E;congruence);reflexivity.
Qed.
Theorem front_prefix_fresh_frame array counter schema m slot epoch key1 key2 value count :
  array<>1%nat -> memoArray schema<>1%nat -> memoArray schema<>array -> add (memoControl schema) (W 1)<>counter ->
  FrontPrefixFrame array counter m (memoFreshMemory schema m slot epoch key1 key2 value count).
Proof.
  intros DenseCtl Ctl Array Counter;unfold FrontPrefixFrame;rewrite !memo_fresh_size;split;[reflexivity|split;[reflexivity|split]].
  - apply memo_fresh_control;assumption.
  - intro j;unfold frontDenseRead,memoFreshMemory,memoFreshHead.
    repeat rewrite read_word_set64_other by (intro E;apply (f_equal arr) in E;cbn [arr tier0] in E;congruence);reflexivity.
Qed.
Theorem front_prefix_header_frame array counter schema m epoch base count live :
  array<>1%nat -> memoArray schema<>1%nat -> memoArray schema<>array -> add (memoControl schema) (W 1)<>counter ->
  FrontPrefixFrame array counter m (memoGrowMemory schema m epoch base count live).
Proof.
  intros DenseCtl Ctl Array Counter;unfold FrontPrefixFrame;rewrite !memo_grow_memory_size;split;[reflexivity|split;[reflexivity|split]].
  - apply memo_grow_memory_control;assumption.
  - intro j;unfold frontDenseRead,memoGrowMemory.
    repeat rewrite read_word_set64_other by (intro E;apply (f_equal arr) in E;cbn [arr tier0] in E;congruence);reflexivity.
Qed.
Print Assumptions front_prefix_fresh_frame.
Print Assumptions front_prefix_header_frame.
End AguaLFrontPrefixFrame.
