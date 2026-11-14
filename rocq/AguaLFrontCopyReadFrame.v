(** Exact cells outside a byte-to-word copy interval.  The explicit
    endpoint bound rules out machine-address wrapping. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandleBitOps.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandleBitOps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontCopyReadFrame.
Local Opaque word byte U W add.
Lemma copy_next_unsigned i : U i+1<wordModulus -> U(add i (W 1))=U i+1.
Proof.
  intro Fit;rewrite add_unsigned,(word_constant_value 1) by (unfold wordModulus;lia).
  apply Z.mod_small;pose proof(U_range i);lia.
Qed.
Theorem copy8w_read_frame n m a destination source start x :
  U destination+Z.of_nat n<wordModulus ->
  (U x<U destination \/ U destination+Z.of_nat n<=U x) ->
  readWord(copy8w m a destination source start n) a x=readWord m a x.
Proof.
  revert m destination start;induction n as [|n IH];intros m destination start Fit Outside;[reflexivity|].
  rewrite Nat2Z.inj_succ in Fit,Outside.
  assert(Next:U(add destination(W 1))=U destination+1) by (apply copy_next_unsigned;lia).
  cbn [copy8w];rewrite IH.
  - apply read_word_set64_index;intro Same;subst x;lia.
  - rewrite Next;lia.
  - rewrite Next;lia.
Qed.
Print Assumptions copy8w_read_frame.
End AguaLFrontCopyReadFrame.
