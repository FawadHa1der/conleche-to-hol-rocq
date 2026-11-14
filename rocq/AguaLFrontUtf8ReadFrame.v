(** The actual UTF-8 writer preserves every pool cell outside its output
    interval, when the supplied absolute cursor does not wrap. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory
  AguaLFrontUtf8Model AguaLFrontCopyReadFrame.
Import X64Words AguaL AguaLArenaMemory AguaLFrontUtf8Model AguaLFrontCopyReadFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8ReadFrame.
Local Opaque word byte U W add sub.
Lemma utf8_index_unsigned q base : U base<=U q -> U(sub q base)=U q-U base.
Proof.
  intro Before;rewrite sub_unsigned;apply Z.mod_small.
  pose proof(U_range q);pose proof(U_range base);lia.
Qed.
Theorem utf8_writes_interval_frame xs m tier q base x :
  U base<=U q -> U q+Z.of_nat(List.length xs)<wordModulus ->
  (U x<U q-U base \/ U q-U base+Z.of_nat(List.length xs)<=U x) ->
  readWord(utf8Writes m tier q base xs)(tierA 0 tier)x=readWord m(tierA 0 tier)x.
Proof.
  revert m q;induction xs as [|v xs IH];intros m q Before Fit Outside;[reflexivity|].
  cbn [List.length] in Fit,Outside;rewrite Nat2Z.inj_succ in Fit,Outside.
  assert(Next:U(add q(W 1))=U q+1) by (apply copy_next_unsigned;lia).
  cbn [utf8Writes];rewrite IH.
  - apply read_word_set64_index;intro Same;apply(f_equal U) in Same.
    rewrite utf8_index_unsigned in Same by exact Before;lia.
  - rewrite Next;lia.
  - rewrite Next;lia.
  - rewrite Next;lia.
Qed.
Print Assumptions utf8_writes_interval_frame.
End AguaLFrontUtf8ReadFrame.
