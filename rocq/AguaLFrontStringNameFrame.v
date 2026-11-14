(** Appending to the physical pool preserves all existing name meanings and
    complete hash-cons stores. Live record ranges justify every pool read. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandle
  AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores
  AguaLArenaNullaryAppend AguaLArenaNameNumberRelation AguaLArenaNameStringRecord AguaLArenaNameStringRelation
  AguaLArenaNamePoolBounded AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame AguaLFrontStringStoreFrame.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandle
  AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores
  AguaLArenaNullaryAppend AguaLArenaNameNumberRelation AguaLArenaNameStringRecord AguaLArenaNameStringRelation
  AguaLArenaNamePoolBounded AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame AguaLFrontStringStoreFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStringNameFrame.
Local Opaque word byte U W.
Theorem string_name_record m final t i key : StringWriteFrame m final ->
  PoolPrefixAgree m final(poolTop m) -> NamePoolBounded m -> U t<2 -> U i<U(count(constructorSchema CStr)m t) ->
  NameStringRecord m t i key -> NameStringRecord final t i key.
Proof.
  intros Frame Prefix Bounds Tier Index [Pre Bytes];unfold NameStringRecord;
    rewrite !(string_constructor_field CStr m final t i _ Frame);split;[exact Pre|].
  rewrite(name_pool_bytes_prefix m final(poolTop m) _ _ Prefix (Bounds t i Tier Index));exact Bytes.
Qed.
Theorem string_name_tier rows m final t : StringWriteFrame m final ->
  PoolPrefixAgree m final(poolTop m) -> NamePoolBounded m -> U t<2 ->
  NameTierObserved rows m t -> NameTierObserved rows final t.
Proof.
  intros Frame Prefix Bounds Tier Obs;constructor.
  - rewrite(string_constructor_count CAnon m final t Tier Frame);exact(anon_count _ _ _ Obs).
  - rewrite(string_constructor_count CStr m final t Tier Frame);exact(str_count _ _ _ Obs).
  - rewrite(string_constructor_count CNum m final t Tier Frame);exact(num_count _ _ _ Obs).
  - intros i key At;apply string_name_record with(m:=m);try assumption.
    + apply Z.ltb_lt;exact(name_record_live _ _ i key _ (str_count _ _ _ Obs) At).
    + exact(str_record _ _ _ Obs i key At).
  - intros i key At;unfold NameNumberRecord;rewrite !(string_constructor_field CNum m final t i _ Frame).
    exact(num_record _ _ _ Obs i key At).
Qed.
Theorem string_name_observed names m final : StringWriteFrame m final ->
  PoolPrefixAgree m final(poolTop m) -> NamePoolBounded m -> NameObserved names m -> NameObserved names final.
Proof.
  intros Frame Prefix Bounds [Mode[Low High]];split;[rewrite(string_open m final Frame);exact Mode|].
  split;apply string_name_tier with(m:=m);try assumption;reflexivity.
Qed.
Theorem string_name_anon m final on persistent scratch : StringWriteFrame m final ->
  NullaryStore unit word NameKind(constructorSchema CAnon)m on persistent scratch ->
  NullaryStore unit word NameKind(constructorSchema CAnon)final on persistent scratch.
Proof.
  intros Frame Rel;eapply string_frame_store;
    [exact Frame|intros;exact I|intros;reflexivity|intros;assumption|exact Rel].
Qed.
Theorem string_name_number m final on persistent scratch : StringWriteFrame m final ->
  NameNumberStore m on persistent scratch -> NameNumberStore final on persistent scratch.
Proof.
  intros Frame Rel;eapply string_frame_store;[exact Frame| | | |exact Rel].
  - intros t i key Tier Index;unfold NameNumberRecord;
      rewrite !(string_constructor_field CNum m final t i _ Frame);auto.
  - intros t i;unfold nameNumberHash;rewrite !(string_constructor_field CNum m final t i _ Frame);reflexivity.
  - intros t i key;unfold nameNumberHash;rewrite !(string_constructor_field CNum m final t i _ Frame);auto.
Qed.
Theorem string_name_string m final on persistent scratch : StringWriteFrame m final ->
  PoolPrefixAgree m final(poolTop m) -> NamePoolBounded m ->
  NameStringStore m on persistent scratch -> NameStringStore final on persistent scratch.
Proof.
  intros Frame Prefix Bounds Rel;eapply string_frame_store;[exact Frame| | | |exact Rel].
  - intros t i key Tier Index [Record Hash];split.
    + eapply string_name_record;eassumption.
    + rewrite(string_constructor_field CStr m final t i _ Frame);exact Hash.
  - intros t i;unfold nameStringStoredHash;rewrite(string_constructor_field CStr m final t i _ Frame);reflexivity.
  - intros t i key;unfold nameStringStoredHash;rewrite(string_constructor_field CStr m final t i _ Frame);auto.
Qed.
Theorem string_name_stores names m final : StringWriteFrame m final ->
  PoolPrefixAgree m final(poolTop m) -> NamePoolBounded m -> NameStores names m -> NameStores names final.
Proof.
  intros Frame Prefix Bounds [Obs[Anon[Str Num]]];split.
  - eapply string_name_observed;eassumption.
  - split;[eapply string_name_anon;eassumption|].
    split;[eapply string_name_string;eassumption|eapply string_name_number;eassumption].
Qed.
Print Assumptions string_name_stores.
End AguaLFrontStringNameFrame.
