(** The bit masks in the literal staged readers recover narrow handles.
    In particular the source's index mask retains the wide bit; it agrees
    with the narrow index here because the constructor bounds clear it. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaLArenaHandleFields
  AguaLArenaHandleWords AguaLArenaLevelColumnCode AguaLArenaHandleBitOps.
Import X64Words X64CompilerBin AguaLArenaHandleFields AguaLArenaHandleWords
  AguaLArenaLevelColumnCode AguaLArenaHandleBitOps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaHandleNarrowRead.
Local Opaque U W add mul.
Lemma narrow_word_divisions g t i : U g<16 -> U t<2 -> U i<67108864 ->
  U (narrowWord g t i)/1073741824=2*U t /\
  U (narrowWord g t i)/67108864=32*U t+U g /\
  U (narrowWord g t i)/2147483648=U t /\
  U (narrowWord g t i) mod 67108864=U i.
Proof.
  intros G T I; rewrite narrow_word_value by assumption.
  apply narrow_divisions; pose proof (U_range g); pose proof (U_range t);
    pose proof (U_range i); lia.
Qed.
Theorem narrow_tag_selector g t i : U g<16 -> U t<2 -> U i<67108864 ->
  handleTagSelector (narrowWord g t i)=g.
Proof.
  intros G T I; destruct (narrow_word_divisions g t i G T I) as [_ [D _]].
  unfold handleTagSelector; change (W 31) with (W (Z.ones 5)).
  rewrite word_and_ones by (unfold wordModulus; cbn; lia).
  rewrite word_shift_value by lia.
  change (W ((U (narrowWord g t i)/67108864) mod 32)=g).
  rewrite D; replace ((32*U t+U g) mod 32) with (U g).
  - apply W_U.
  - apply Z.mod_unique with (q:=U t); [left; pose proof (U_range g); lia|lia].
Qed.
Theorem narrow_tier_reader g t i : U g<16 -> U t<2 -> U i<67108864 ->
  handleTierWord (narrowWord g t i)=t.
Proof.
  intros G T I; destruct (narrow_word_divisions g t i G T I) as [_ [_ [D _]]].
  unfold handleTierWord; change (W 1) with (W (Z.ones 1)).
  rewrite word_and_ones by (unfold wordModulus; cbn; lia).
  rewrite word_shift_value by lia.
  change (W ((U (narrowWord g t i)/2147483648) mod 2)=t).
  rewrite D,Z.mod_small by (pose proof (U_range t); lia); apply W_U.
Qed.
Theorem narrow_shape_reader g t i : U g<16 -> U t<2 -> U i<67108864 ->
  evalBin BAnd (evalBin BShr (narrowWord g t i) (W 30)) (W 1)=W 0.
Proof.
  intros G T I; destruct (narrow_word_divisions g t i G T I) as [D _].
  change (W 1) with (W (Z.ones 1)).
  rewrite word_and_ones by (unfold wordModulus; cbn; lia).
  rewrite word_shift_value by lia.
  change (W ((U (narrowWord g t i)/1073741824) mod 2)=W 0).
  now rewrite D,even_mod_two.
Qed.
Theorem narrow_index_reader g t i : U g<16 -> U t<2 -> U i<67108864 ->
  handleIndexWord (narrowWord g t i)=i.
Proof.
  intros G T I; destruct (narrow_word_divisions g t i G T I) as [D [_ [_ M]]].
  unfold handleIndexWord,evalBin.
  rewrite (word_constant_value 1140850687) by (unfold wordModulus; lia).
  rewrite index_mask_clear; [rewrite M; apply W_U|].
  now rewrite D,even_mod_two.
Qed.
Theorem narrow_general_reader g t i : U g<16 -> U t<2 -> U i<67108864 ->
  handleGeneralIndex (narrowWord g t i)=i.
Proof.
  intros G T I; destruct (narrow_word_divisions g t i G T I) as [_ [_ [_ M]]].
  unfold handleGeneralIndex; rewrite narrow_shape_reader by assumption.
  assert (K:add (mul (W 0) (W 1006632960)) (W 67108863)=W (Z.ones 26)) by reflexivity.
  rewrite K; unfold evalBin.
  rewrite (word_constant_value (Z.ones 26)) by (unfold wordModulus; cbn; lia).
  rewrite Z.land_comm,Z.land_ones by lia.
  change (W (U (narrowWord g t i) mod 67108864)=i).
  rewrite M; apply W_U.
Qed.
Print Assumptions narrow_tag_selector.
Print Assumptions narrow_general_reader.
End AguaLArenaHandleNarrowRead.
