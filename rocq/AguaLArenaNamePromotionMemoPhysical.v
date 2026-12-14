(** Source-only F4: the transparent typed MemoRelation, its exact bridge
    to the existing full-word sparse relation, and empty specialization.
    The bridge proves bounded-key/value correspondence; it does not assign
    liveness or meaning to a structural sparse map. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaMemory
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoAtPointwise
 AguaLFrontIdSparseRelation AguaLFrontTableOverwrite AguaLArenaNamePromotionMemoCodec.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaMemory
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoAtPointwise
 AguaLFrontIdSparseRelation AguaLFrontTableOverwrite AguaLArenaNamePromotionMemoCodec.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionMemoPhysical.

Definition NamePromotionMemoPhysical m memo :=
 MemoRelation(handle NameKind)(handle NameKind)namePromotionMemoSchema
  namePromotionMemoCodec NamePromotionMemoValue m memo.

Theorem name_memo_physical_to_front m memo : NamePromotionMemoPhysical m memo ->
 FrontSparseRelation namePromotionMemoSchema m(namePromotionMemoWords memo).
Proof.
 intros[Room[Stamp[Region[At[Unique Reach]]]]].
 split;[exact Room|split;[exact Stamp|split;[exact Region|]]].
 split.
 - intros j Inside Live Allowed.
   destruct(At j Inside Live Allowed)as[[Fit Zero][result[Found Reading]]].
   split;[split;[exact Allowed|exact Zero]|].
   exists(encode result);split.
   + change(namePromotionMemoWords memo(memoKey1 namePromotionMemoSchema m j)=Some(encode result)).
     cbn[namePromotionMemoCodec decodeKey]in Found.
     unfold namePromotionMemoWords;rewrite(proj2(Z.ltb_lt _ _)Fit),Found;reflexivity.
   + split;[exact Reading|apply name_memo_encoded_fit].
 - split;[exact Unique|].
   intros key value Found;destruct(name_memo_words_some memo key value Found)as[Fit[result[Hit Value]]].
   destruct(Reach(decode key)result Hit)as[Round[Allowed[distance[Live[Key1[Key2 Path]]]]]].
   assert(Encoded:encode(@decode NameKind key)=key)by(apply encode_decode;exact Fit).
   cbn[namePromotionMemoCodec decodeKey encodeKey fst snd]in Allowed,Live,Key1,Key2,Path.
   rewrite Encoded in Allowed,Live,Key1,Key2,Path.
   split;[reflexivity|split;[exact Allowed|exists distance;split;[exact Live|]]].
   split;[exact Key1|split;[exact Key2|exact Path]].
Qed.

Theorem name_memo_physical_from_front m memo sparse :
 (forall key,sparse key=namePromotionMemoWords memo key) ->
 FrontSparseRelation namePromotionMemoSchema m sparse -> NamePromotionMemoPhysical m memo.
Proof.
 intros Agreement[Room[Stamp[Region[At[Unique Reach]]]]].
 split;[exact Room|split;[exact Stamp|split;[exact Region|]]].
 split.
 - intros j Inside Live Allowed.
   destruct(At j Inside Live Allowed)as[[NotTomb Zero][stored[Found[Reading Fits]]]].
   change(sparse(memoKey1 namePromotionMemoSchema m j)=Some stored)in Found.
   rewrite Agreement in Found.
   destruct(name_memo_words_some memo(memoKey1 namePromotionMemoSchema m j)stored Found)
    as[Fit[result[Hit Value]]].
   split;[split;assumption|exists result;split;[exact Hit|]].
   unfold NamePromotionMemoValue;rewrite Reading;exact Value.
 - split;[exact Unique|].
   intros key result Hit.
   assert(Found:sparse(encode key)=Some(encode result)).
   { rewrite Agreement,name_memo_words_encoded,Hit;reflexivity. }
   destruct(Reach(encode key)(encode result)Found)as[Round[Allowed[distance[Live[Key1[Key2 Path]]]]]].
   split;[apply decode_encode|split;[exact Allowed|exists distance]].
   split;[exact Live|split;[exact Key1|split;[exact Key2|exact Path]]].
Qed.

Theorem name_memo_physical_bind_from_front m memo key result :
 FrontSparseRelation namePromotionMemoSchema m
  (bindFront(namePromotionMemoWords memo)(encode key)(encode result)) ->
 NamePromotionMemoPhysical m(namePromotionMemoBind memo key result).
Proof.
 intro Physical;eapply name_memo_physical_from_front;[|exact Physical].
 intro other;symmetry;apply name_memo_words_bind.
Qed.

Theorem name_memo_physical_empty_from_front m :
 FrontSparseRelation namePromotionMemoSchema m(fun _=>None) ->
 NamePromotionMemoPhysical m namePromotionMemoEmpty.
Proof.
 intro Physical;eapply name_memo_physical_from_front;[|exact Physical].
 intro key;symmetry;apply name_memo_words_empty.
Qed.

(** Explicit zero-initialized memory is sufficient here. This is not an
    assertion that epoch clear or arbitrary prior maps produce zero bytes. *)
Theorem name_memo_physical_zero m :
 U(memoControl namePromotionMemoSchema)+2<=Z.of_nat(List.length(words m(tier0 1))) ->
 (forall x,readWord m(tier0 1)x=W 0) ->
 (forall x,readWord m(tier0(memoArray namePromotionMemoSchema))x=W 0) ->
 NamePromotionMemoPhysical m namePromotionMemoEmpty.
Proof. intros Room Ctl Array;apply memo_relation_zero;assumption. Qed.

Theorem name_memo_physical_pointwise m before after :
 (forall key,before key=after key) -> NamePromotionMemoPhysical m before -> NamePromotionMemoPhysical m after.
Proof.
 intros Equal[Room[Stamp[Region At]]];split;[exact Room|split;[exact Stamp|split;[exact Region|]]].
 eapply memo_at_pointwise;[exact Equal|exact At].
Qed.

End AguaLArenaNamePromotionMemoPhysical.
Print Assumptions AguaLArenaNamePromotionMemoPhysical.name_memo_physical_to_front.
Print Assumptions AguaLArenaNamePromotionMemoPhysical.name_memo_physical_from_front.
Print Assumptions AguaLArenaNamePromotionMemoPhysical.name_memo_physical_bind_from_front.
Print Assumptions AguaLArenaNamePromotionMemoPhysical.name_memo_physical_empty_from_front.
Print Assumptions AguaLArenaNamePromotionMemoPhysical.name_memo_physical_zero.
Print Assumptions AguaLArenaNamePromotionMemoPhysical.name_memo_physical_pointwise.
