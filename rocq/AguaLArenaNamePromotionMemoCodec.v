(** Source-only F4: exact typed name-handle memo codec and pointwise word
    projection. Schema146/control140 is the name promotion memo. Bounded
    keys and encoded values are separate from semantic liveness/equality.
    No functional extensionality, recursive result or endpoint is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaMemoLayout
 AguaLArenaMemoRelation AguaLArenaTypedNameOperations AguaLArenaTypedInternProjection
 AguaLFrontTableOverwrite.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaMemoLayout
 AguaLArenaMemoRelation AguaLArenaTypedNameOperations AguaLArenaTypedInternProjection
 AguaLFrontTableOverwrite.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionMemoCodec.

Definition namePromotionMemoSchema := MemoSchema 146(W 140).
Definition NamePromotionMemo := handle NameKind -> option(handle NameKind).
Definition namePromotionMemoEmpty : NamePromotionMemo := fun _=>None.
Definition namePromotionMemoBind (memo:NamePromotionMemo)(key result:handle NameKind) : NamePromotionMemo :=
 fun other=>if nParentEq other key then Some result else memo other.
Definition namePromotionMemoWords (memo:NamePromotionMemo)(key:word) : option word :=
 if U key <? hmodulus then option_map encode(memo(decode key))else None.
Definition NamePromotionMemoValue (_:mem)(stored:word)(result:handle NameKind) : Prop :=
 stored=encode result.

Lemma name_memo_encoded_fit (h:handle NameKind) : U(encode h)<hmodulus.
Proof. rewrite encoded_unsigned;exact(proj2(value_range NameKind h)). Qed.
Lemma name_memo_bounded_not_tombstone w : U w<hmodulus -> w<>tombstone.
Proof.
 intros Fit Same;subst w;change(18446744073709551615<hmodulus)in Fit;unfold hmodulus in Fit;lia.
Qed.
Lemma name_memo_key_allowed (h:handle NameKind) : encode h<>tombstone.
Proof. apply name_memo_bounded_not_tombstone;apply name_memo_encoded_fit. Qed.
Lemma name_memo_codec_roundtrip a b : U a<hmodulus /\ b=W 0 ->
 (encode(@decode NameKind a),W 0)=(a,b).
Proof. intros[Fit Zero];rewrite encode_decode by exact Fit;rewrite Zero;reflexivity. Qed.
Lemma name_memo_codec_not_tombstone a b : U a<hmodulus /\ b=W 0 -> a<>tombstone.
Proof. intros[Fit Zero];apply name_memo_bounded_not_tombstone;exact Fit. Qed.
Definition namePromotionMemoCodec : memoCodec(handle NameKind) :=
 MemoCodec(handle NameKind)(fun a _=>decode a)(fun h=>(encode h,W 0))
  (fun a b=>U a<hmodulus /\ b=W 0)name_memo_codec_roundtrip name_memo_codec_not_tombstone.

Theorem name_memo_words_encoded memo (key:handle NameKind) :
 namePromotionMemoWords memo(encode key)=option_map encode(memo key).
Proof.
 unfold namePromotionMemoWords;rewrite(proj2(Z.ltb_lt _ _)(name_memo_encoded_fit key)),decode_encode;reflexivity.
Qed.
Theorem name_memo_words_some memo key value : namePromotionMemoWords memo key=Some value ->
 U key<hmodulus /\ exists result,memo(decode key)=Some result /\ value=encode result.
Proof.
 unfold namePromotionMemoWords;destruct(U key<?hmodulus)eqn:Fit;[|discriminate].
 destruct(memo(decode key))as[result|]eqn:Hit;cbn[option_map];[|discriminate].
 intro Same;injection Same as Value;split;[apply Z.ltb_lt;exact Fit|].
 exists result;split;[reflexivity|symmetry;exact Value].
Qed.
Theorem name_memo_words_empty key : namePromotionMemoWords namePromotionMemoEmpty key=None.
Proof. unfold namePromotionMemoWords,namePromotionMemoEmpty;destruct(U key<?hmodulus);reflexivity. Qed.
Theorem name_memo_bind_here memo key result : namePromotionMemoBind memo key result key=Some result.
Proof. unfold namePromotionMemoBind;rewrite(proj2(n_parent_eq_law key key)eq_refl);reflexivity. Qed.
Theorem name_memo_bind_other memo key result other : other<>key ->
 namePromotionMemoBind memo key result other=memo other.
Proof.
 intro Different;unfold namePromotionMemoBind;destruct(nParentEq other key)eqn:Same;[|reflexivity].
 apply n_parent_eq_law in Same;contradiction.
Qed.
Theorem name_memo_words_bind memo key result wordKey :
 namePromotionMemoWords(namePromotionMemoBind memo key result)wordKey=
 bindFront(namePromotionMemoWords memo)(encode key)(encode result)wordKey.
Proof.
 unfold namePromotionMemoWords,namePromotionMemoBind,bindFront.
 destruct(U wordKey<?hmodulus)eqn:Fit.
 - apply Z.ltb_lt in Fit.
   assert(Same:nParentEq(@decode NameKind wordKey)key=eqb wordKey(encode key)).
   { rewrite <-encoded_name_equality,encode_decode by exact Fit;reflexivity. }
   rewrite Same;destruct(eqb wordKey(encode key));reflexivity.
 - destruct(eqb wordKey(encode key))eqn:Same;[|reflexivity].
   apply X64Words.eqb_spec in Same;subst wordKey.
   apply Z.ltb_ge in Fit;pose proof(name_memo_encoded_fit key);lia.
Qed.

End AguaLArenaNamePromotionMemoCodec.
Print Assumptions AguaLArenaNamePromotionMemoCodec.name_memo_encoded_fit.
Print Assumptions AguaLArenaNamePromotionMemoCodec.name_memo_bounded_not_tombstone.
Print Assumptions AguaLArenaNamePromotionMemoCodec.name_memo_key_allowed.
Print Assumptions AguaLArenaNamePromotionMemoCodec.name_memo_codec_roundtrip.
Print Assumptions AguaLArenaNamePromotionMemoCodec.name_memo_codec_not_tombstone.
Print Assumptions AguaLArenaNamePromotionMemoCodec.name_memo_words_encoded.
Print Assumptions AguaLArenaNamePromotionMemoCodec.name_memo_words_some.
Print Assumptions AguaLArenaNamePromotionMemoCodec.name_memo_words_empty.
Print Assumptions AguaLArenaNamePromotionMemoCodec.name_memo_bind_here.
Print Assumptions AguaLArenaNamePromotionMemoCodec.name_memo_bind_other.
Print Assumptions AguaLArenaNamePromotionMemoCodec.name_memo_words_bind.
