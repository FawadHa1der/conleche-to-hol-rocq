(** Actual UTF-8 stores produce precisely the specified encoded word
    sequence at every in-range destination cell. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLArenaWriteRecordValue AguaLFrontUtf8Model AguaLFrontCopyReadFrame AguaLFrontUtf8ReadFrame.
Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue
  AguaLFrontUtf8Model AguaLFrontCopyReadFrame AguaLFrontUtf8ReadFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8ReadValue.
Local Opaque word byte U W add sub.
Theorem utf8_writes_interval_value xs m tier q base x :
  U base<=U q -> U q+Z.of_nat(List.length xs)<wordModulus ->
  U q-U base+Z.of_nat(List.length xs)<=Z.of_nat(List.length(words m(tierA 0 tier))) ->
  U q-U base<=U x<U q-U base+Z.of_nat(List.length xs) ->
  readWord(utf8Writes m tier q base xs)(tierA 0 tier)x=getD(W 0)xs(U x-(U q-U base)).
Proof.
  revert m q;induction xs as [|v xs IH];intros m q Before Fit Room Inside.
  - cbn in Inside;lia.
  - cbn [List.length] in Fit,Room,Inside;rewrite Nat2Z.inj_succ in Fit,Room,Inside.
    assert(Next:U(add q(W 1))=U q+1) by (apply copy_next_unsigned;lia).
    cbn [utf8Writes];destruct(Z.eq_dec(U x)(U q-U base)) as [Same|Apart].
    + assert(Equal:x=sub q base) by (apply U_injective;rewrite utf8_index_unsigned by exact Before;exact Same).
      rewrite utf8_writes_interval_frame by (rewrite ?Next;lia).
      rewrite Equal,read_word_here by (unfold bound;rewrite utf8_index_unsigned by exact Before;apply Z.ltb_lt;lia).
      rewrite utf8_index_unsigned by exact Before;rewrite Z.sub_diag;reflexivity.
    + rewrite IH;try rewrite Next;try rewrite size_set64;try lia.
      unfold getD at 2;cbn [getZ].
      rewrite (proj2(Z.eqb_neq (U x-(U q-U base))0)ltac:(lia)),
        (proj2(Z.ltb_lt 0(U x-(U q-U base)))ltac:(lia)).
      replace(U x-(U q+1-U base)) with(U x-(U q-U base)-1) by lia;reflexivity.
Qed.
Print Assumptions utf8_writes_interval_value.
End AguaLFrontUtf8ReadValue.
