(** The real L word arithmetic constructs exactly the con-ron 32-bit
    handles under the store schema's tag/tier/index bounds. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleFields.
Import X64Words AguaLArenaHandle AguaLArenaHandleFields.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaHandleWords.
Definition narrowWord g t i := add (add (mul t (W 2147483648)) (mul g (W 67108864))) i.
Definition wideWord t i := add (add (W 1073741824) (mul t (W 2147483648))) i.
Lemma tier_base_unsigned : U (W 2147483648)=2147483648.
Proof. reflexivity. Qed.
Lemma tag_base_unsigned : U (W 67108864)=67108864.
Proof. reflexivity. Qed.
Lemma wide_base_unsigned : U (W 1073741824)=1073741824.
Proof. reflexivity. Qed.
Local Opaque U W add mul.
Theorem narrow_word_value g t i : U g<16 -> U t<2 -> U i<67108864 ->
  U (narrowWord g t i)=U t*2147483648+U g*67108864+U i.
Proof.
  intros G T I; pose proof (U_range g); pose proof (U_range t); pose proof (U_range i).
  assert (TR:U (mul t (W 2147483648))=U t*2147483648).
  { rewrite mul_unsigned,tier_base_unsigned; apply Z.mod_small; unfold wordModulus; lia. }
  assert (GR:U (mul g (W 67108864))=U g*67108864).
  { rewrite mul_unsigned,tag_base_unsigned; apply Z.mod_small; unfold wordModulus; lia. }
  assert (Sum:U (add (mul t (W 2147483648)) (mul g (W 67108864)))=U t*2147483648+U g*67108864).
  { rewrite add_unsigned,TR,GR; apply Z.mod_small; unfold wordModulus; lia. }
  unfold narrowWord; rewrite add_unsigned,Sum; apply Z.mod_small; unfold wordModulus; lia.
Qed.
Theorem wide_word_value t i : U t<2 -> U i<1073741824 ->
  U (wideWord t i)=U t*2147483648+1073741824+U i.
Proof.
  intros T I; pose proof (U_range t); pose proof (U_range i).
  assert (TR:U (mul t (W 2147483648))=U t*2147483648).
  { rewrite mul_unsigned,tier_base_unsigned; apply Z.mod_small; unfold wordModulus; lia. }
  assert (Sum:U (add (W 1073741824) (mul t (W 2147483648)))=1073741824+U t*2147483648).
  { rewrite add_unsigned,wide_base_unsigned,TR; apply Z.mod_small; unfold wordModulus; lia. }
  unfold wideWord; rewrite add_unsigned,Sum,Z.mod_small by (unfold wordModulus; lia); lia.
Qed.
Theorem narrow_word_fit g t i : U g<16 -> U t<2 -> U i<67108864 -> U (narrowWord g t i)<hmodulus.
Proof. intros; rewrite narrow_word_value by assumption; unfold hmodulus; lia. Qed.
Theorem wide_word_fit t i : U t<2 -> U i<1073741824 -> U (wideWord t i)<hmodulus.
Proof. intros; rewrite wide_word_value by assumption; unfold hmodulus; lia. Qed.
Theorem decode_narrow_word k g t i : U g<16 -> U t<2 -> U i<67108864 ->
  @decode k (narrowWord g t i)=narrow (U g) (U t) (U i).
Proof.
  intros G T I; unfold decode,narrow; rewrite narrow_word_value by assumption; reflexivity.
Qed.
Theorem decode_wide_word k t i : U t<2 -> U i<1073741824 ->
  @decode k (wideWord t i)=wide (U t) (U i).
Proof. intros T I; unfold decode,wide; rewrite wide_word_value by assumption; reflexivity. Qed.
Theorem decoded_narrow_fields k g t i : U g<16 -> U t<2 -> U i<67108864 ->
  isWide (@decode k (narrowWord g t i))=false /\ tag (@decode k (narrowWord g t i))=U g /\
  tier (@decode k (narrowWord g t i))=U t /\ index (@decode k (narrowWord g t i))=U i.
Proof.
  intros G T I; rewrite decode_narrow_word by assumption; apply narrow_fields;
    pose proof (U_range g); pose proof (U_range t); pose proof (U_range i); lia.
Qed.
Theorem decoded_wide_fields k t i : U t<2 -> U i<1073741824 ->
  isWide (@decode k (wideWord t i))=true /\ tag (@decode k (wideWord t i))=4 /\
  tier (@decode k (wideWord t i))=U t /\ index (@decode k (wideWord t i))=U i.
Proof.
  intros T I; rewrite decode_wide_word by assumption; apply wide_fields;
    pose proof (U_range t); pose proof (U_range i); lia.
Qed.
Print Assumptions decoded_narrow_fields.
Print Assumptions decoded_wide_fields.
End AguaLArenaHandleWords.
