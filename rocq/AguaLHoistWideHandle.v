(** The original application walk's wide-handle bit operations recover
    the same concrete tier and index as the checked expression decoder. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords
 AguaLArenaHandleBitOps AguaLArenaHandleWideRead AguaLArenaLevelColumnCode.
Import X64Words X64CompilerBin AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords
 AguaLArenaHandleBitOps AguaLArenaHandleWideRead AguaLArenaLevelColumnCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistWideHandle.
Definition wideIndexWord h:=evalBin BAnd(add(W 1073741824)h)(W 2147483647).
Local Opaque U W add mul.
Theorem wide_tier t i:U t<2->U i<1073741824->handleTierWord(wideWord t i)=t.
Proof.
 intros Tier Index;unfold handleTierWord;change(W 1)with(W(Z.ones 1)).
 rewrite word_and_ones by(unfold wordModulus;cbn;lia);rewrite word_shift_value by lia.
 change(W((U(wideWord t i)/2147483648)mod 2)=t);rewrite wide_word_value by assumption.
 assert(D:(U t*2147483648+1073741824+U i)/2147483648=U t).
 { symmetry;apply Z.div_unique with(r:=1073741824+U i);pose proof(U_range i);[left;lia|lia]. }
 rewrite D,Z.mod_small by(pose proof(U_range t);lia);apply W_U.
Qed.
Theorem wide_index t i:U t<2->U i<1073741824->wideIndexWord(wideWord t i)=i.
Proof.
 intros Tier Index;unfold wideIndexWord;change(W 2147483647)with(W(Z.ones 31)).
 rewrite word_and_ones by(unfold wordModulus;cbn;lia);rewrite add_unsigned.
 change(W(((1073741824+U(wideWord t i))mod wordModulus)mod 2147483648)=i).
 rewrite wide_word_value by assumption.
 rewrite(Z.mod_small(1073741824+(U t*2147483648+1073741824+U i))wordModulus)by(unfold wordModulus;pose proof(U_range t);pose proof(U_range i);lia).
 replace((1073741824+(U t*2147483648+1073741824+U i))mod 2147483648)with(U i).
 - apply W_U.
 - apply Z.mod_unique with(q:=U t+1);pose proof(U_range i);[left;lia|lia].
Qed.
Theorem decoded k h:U h<hmodulus->isWide(@decode k h)=true->
 handleTierWord h=W(tier(@decode k h))/\wideIndexWord h=W(index(@decode k h)).
Proof.
 intros Fit Shape;pose proof(handle_tier_bound k(decode h))as T;pose proof(handle_index_bound k(decode h))as I;rewrite Shape in I.
 assert(TW:U(W(tier(@decode k h)))=tier(@decode k h))by(apply word_constant_value;unfold wordModulus;lia).
 assert(IW:U(W(index(@decode k h)))=index(@decode k h))by(apply word_constant_value;unfold wordModulus;lia).
 pose proof(wide_tier(W(tier(@decode k h)))(W(index(@decode k h)))ltac:(rewrite TW;lia)ltac:(rewrite IW;lia))as Tier.
 pose proof(wide_index(W(tier(@decode k h)))(W(index(@decode k h)))ltac:(rewrite TW;lia)ltac:(rewrite IW;lia))as Index.
 rewrite(wide_word_eta k h Fit Shape)in Tier,Index;exact(conj Tier Index).
Qed.
End AguaLHoistWideHandle.
Print Assumptions AguaLHoistWideHandle.decoded.
