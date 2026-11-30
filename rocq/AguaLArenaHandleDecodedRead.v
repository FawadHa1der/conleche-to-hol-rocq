(** Actual bit readers and literal dispatch agree with decoded bounded
    handles. No runtime tag or payload decoder is supplied as an oracle. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleBitOps
 AguaLArenaHandleWords AguaLArenaHandleNarrowEta AguaLArenaHandleNarrowRead AguaLArenaHandleWideRead
 AguaLArenaLevelColumnCode AguaLArenaHandleTagTable.
Import X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleBitOps
 AguaLArenaHandleWords AguaLArenaHandleNarrowEta AguaLArenaHandleNarrowRead AguaLArenaHandleWideRead
 AguaLArenaLevelColumnCode AguaLArenaHandleTagTable.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaHandleDecodedRead.
Local Opaque U W.
Theorem narrow_decoded_read k h:U h<hmodulus->isWide(@decode k h)=false->
 handleTagWord arenaTagTable h=W(tag(@decode k h))/\
 handleTierWord h=W(tier(@decode k h))/\handleIndexWord h=W(index(@decode k h)).
Proof.
 intros Fit Shape;destruct(narrow_field_bounds k(decode h)Shape)as[G[T I]].
 assert(GW:U(W(tag(@decode k h)))=tag(@decode k h))by(apply word_constant_value;unfold wordModulus;lia).
 assert(TW:U(W(tier(@decode k h)))=tier(@decode k h))by(apply word_constant_value;unfold wordModulus;lia).
 assert(IW:U(W(index(@decode k h)))=index(@decode k h))by(apply word_constant_value;unfold wordModulus;lia).
 pose proof(narrow_tag_reader (W(tag(@decode k h))) (W(tier(@decode k h))) (W(index(@decode k h))) ltac:(rewrite GW;lia)ltac:(rewrite TW;lia)ltac:(rewrite IW;lia))as Tag.
 pose proof(narrow_tier_reader (W(tag(@decode k h))) (W(tier(@decode k h))) (W(index(@decode k h))) ltac:(rewrite GW;lia)ltac:(rewrite TW;lia)ltac:(rewrite IW;lia))as Tier.
 pose proof(narrow_index_reader (W(tag(@decode k h))) (W(tier(@decode k h))) (W(index(@decode k h))) ltac:(rewrite GW;lia)ltac:(rewrite TW;lia)ltac:(rewrite IW;lia))as Index.
 rewrite(narrow_word_eta k h Fit Shape)in Tag,Tier,Index;auto.
Qed.
Theorem decoded_tag_read k h:U h<hmodulus->handleTagWord arenaTagTable h=W(tag(@decode k h)).
Proof.
 intro Fit;destruct(isWide(@decode k h))eqn:Shape.
 - pose proof(handle_tier_bound k(decode h))as T;pose proof(handle_index_bound k(decode h))as I;rewrite Shape in I.
   assert(TW:U(W(tier(@decode k h)))=tier(@decode k h))by(apply word_constant_value;unfold wordModulus;lia).
   assert(IW:U(W(index(@decode k h)))=index(@decode k h))by(apply word_constant_value;unfold wordModulus;lia).
   pose proof(wide_tag_reader (W(tier(@decode k h))) (W(index(@decode k h))) ltac:(rewrite TW;lia)ltac:(rewrite IW;lia))as Tag.
   rewrite(wide_word_eta k h Fit Shape)in Tag;unfold tag;rewrite Shape;exact Tag.
 - exact(proj1(narrow_decoded_read k h Fit Shape)).
Qed.
End AguaLArenaHandleDecodedRead.
Print Assumptions AguaLArenaHandleDecodedRead.decoded_tag_read.
