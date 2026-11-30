(** The actual literal tag-table lookup maps every wide application handle
    to tag four, including all sixteen selector positions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords AguaLArenaHandleEta
 AguaLArenaLevelColumnCode AguaLArenaHandleBitOps AguaLArenaHandleTagTable.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords AguaLArenaHandleEta
 AguaLArenaLevelColumnCode AguaLArenaHandleBitOps AguaLArenaHandleTagTable.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaHandleWideRead.
Lemma tag_table_wide_nat n:(16<=n<32)%nat->nth_error arenaTagTable n=Some(B 4).
Proof. intros Bound;do 32(destruct n as[|n];[try lia;reflexivity|]);lia. Qed.
Local Opaque U W B UB add mul.
Lemma wide_word_eta k h:U h<hmodulus->isWide(@decode k h)=true->
 wideWord(W(tier(@decode k h)))(W(index(@decode k h)))=h.
Proof.
 intros Fit Shape;pose proof(handle_tier_bound k(decode h))as T.
 pose proof(handle_index_bound k(decode h))as I;rewrite Shape in I.
 assert(TW:U(W(tier(@decode k h)))=tier(@decode k h))by(apply word_constant_value;unfold wordModulus;lia).
 assert(IW:U(W(index(@decode k h)))=index(@decode k h))by(apply word_constant_value;unfold wordModulus;lia).
 apply(decode_injective k);[apply wide_word_fit;rewrite ?TW,?IW;lia|exact Fit|].
 rewrite decode_wide_word by(rewrite ?TW,?IW;lia);rewrite TW,IW.
 pose proof(handle_eta k(decode h))as Eta;now rewrite Shape in Eta.
Qed.
Lemma wide_tag_selector_value t i:U t<2->U i<1073741824->
 U(handleTagSelector(wideWord t i))=16+U i/67108864.
Proof.
 intros T I;pose proof(U_range t);pose proof(U_range i).
 assert(Q:0<=U i/67108864<16)by(split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
 unfold handleTagSelector;change(W 31)with(W(Z.ones 5)).
 rewrite word_and_ones by(unfold wordModulus;cbn;lia).
 rewrite word_shift_value by lia.
 change(U(W((U(wideWord t i)/67108864)mod 32))=16+U i/67108864).
 rewrite wide_word_value by assumption.
 assert(D:(U t*2147483648+1073741824+U i)/67108864=32*U t+16+U i/67108864).
 { symmetry;apply Z.div_unique with(r:=U i mod 67108864);[left;apply Z.mod_pos_bound;lia|].
   pose proof(Z.div_mod(U i)67108864 ltac:(lia));lia. }
 rewrite D;replace((32*U t+16+U i/67108864)mod 32)with(16+U i/67108864).
 - apply word_constant_value;unfold wordModulus;lia.
 - apply Z.mod_unique with(q:=U t);[left;lia|lia].
Qed.
Theorem wide_tag_reader t i:U t<2->U i<1073741824->
 handleTagWord arenaTagTable(wideWord t i)=W 4.
Proof.
 intros T I;pose proof(U_range i).
 assert(Q:0<=U i/67108864<16)by(split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
 unfold handleTagWord,getD;rewrite getZ_word.
 rewrite tag_table_wide_nat.
 - rewrite UB_B;reflexivity.
 - rewrite wide_tag_selector_value by assumption;lia.
Qed.
End AguaLArenaHandleWideRead.
Print Assumptions AguaLArenaHandleWideRead.wide_tag_reader.
