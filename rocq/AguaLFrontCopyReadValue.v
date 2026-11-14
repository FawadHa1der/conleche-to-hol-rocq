(** Each cell written by the actual bulk-copy operation contains exactly
    the corresponding zero-extended input byte. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLArenaWriteRecordValue AguaLFrontCopyReadFrame.
Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue AguaLFrontCopyReadFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontCopyReadValue.
Local Opaque word byte U W add.
Theorem copy8w_read_value n m a destination source start x :
  U destination+Z.of_nat n<wordModulus -> U start+Z.of_nat n<wordModulus ->
  U destination+Z.of_nat n<=Z.of_nat(List.length(words m a)) ->
  U destination<=U x<U destination+Z.of_nat n ->
  readWord(copy8w m a destination source start n) a x=
    W(UB(getD(B 0) source (U start+U x-U destination))).
Proof.
  revert m destination start;induction n as [|n IH];intros m destination start Fit Input Room Inside.
  - cbn in Inside;lia.
  - rewrite Nat2Z.inj_succ in Fit,Input,Room,Inside.
    assert(Next:U(add destination(W 1))=U destination+1) by (apply copy_next_unsigned;lia).
    assert(Source:U(add start(W 1))=U start+1) by (apply copy_next_unsigned;lia).
    cbn [copy8w];destruct(Z.eq_dec(U x)(U destination)) as [Same|Apart].
    + assert(Equal:x=destination) by (apply U_injective;exact Same);subst x.
      rewrite copy8w_read_frame by (rewrite Next;lia).
      rewrite read_word_here by (unfold bound;apply Z.ltb_lt;lia).
      replace(U start+U destination-U destination) with(U start) by lia;reflexivity.
    + rewrite IH;try rewrite Next;try rewrite Source;try rewrite size_set64;try lia.
      replace(U start+1+U x-(U destination+1)) with(U start+U x-U destination) by lia;reflexivity.
Qed.
Print Assumptions copy8w_read_value.
End AguaLFrontCopyReadValue.
