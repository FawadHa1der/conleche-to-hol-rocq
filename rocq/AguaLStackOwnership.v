(** Stack ownership and unsigned arithmetic linking a stack-limit check to
    the actual bytes below the incoming RSP. No non-wrapping address fact is
    assumed implicitly. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership.
Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLStackOwnership.
Definition StackOwned d lo hi := forall a,U lo<=U a<U hi -> Owned (dmem d) a.
Definition FrameOwned d base words := forall j,(j<8*words)%nat -> Owned (dmem d) (offset base j).
Lemma subtract_small a z : 0<=z<=U a -> U (sub a (W z))=U a-z.
Proof.
  intro Bound; pose proof (U_range a) as Range.
  assert (Fit: 0<=z<wordModulus) by lia.
  rewrite sub_unsigned,U_W,(Z.mod_small z wordModulus Fit).
  apply Z.mod_small; lia.
Qed.
Lemma frame_byte_unsigned sp words j : 8*Z.of_nat words<=U sp -> (j<8*words)%nat ->
  U (offset (sub sp (W (8*Z.of_nat words))) j)=U sp-8*Z.of_nat words+Z.of_nat j.
Proof.
  intros Enough J; pose proof (U_range sp); unfold offset; rewrite U_W,subtract_small by lia.
  apply Z.mod_small; lia.
Qed.
Theorem stack_owns_frame d lo hi sp words : StackOwned d lo hi ->
  U lo<=U sp-8*Z.of_nat words -> U sp<=U hi ->
  FrameOwned d (sub sp (W (8*Z.of_nat words))) words.
Proof.
  intros Owned Lower Upper j J; apply Owned; pose proof (U_range lo).
  rewrite frame_byte_unsigned by lia; lia.
Qed.
Lemma frame_word_owned d base words x : FrameOwned d base words -> (x<words)%nat ->
  exists v,load 8 (dmem d) (offset base (8*x))=Some v.
Proof.
  intros Owned X; apply load_owned; intros j J; rewrite offset_add; apply Owned; lia.
Qed.
End AguaLStackOwnership.
