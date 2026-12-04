(** Copy-only promotion transport.  The generic store lemmas require record
    preservation only for actual live rows, derived from nth_error and the
    pre-store's exact count.  No arbitrary-index record oracle is used.

    PoolGrow0 changes physical pool storage while the typed NStore itself
    is unchanged.  Therefore its complete twelve-clause NWFAt is retained.
    This is not an internPersistent theorem: temporary flag changes and the
    transient loss of scratch/persistent freshness need a separate bracket
    invariant and an actual dropScratch proof. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import StringStorage X64Words AguaL AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
 AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaStoreReadFrame
 AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolGrow0 AguaLArenaPoolReadback
 AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNamePoolBytes
 AguaLArenaNameStringHash AguaLArenaNameStringRecord AguaLArenaNameStringRelation
 AguaLArenaNameNumberRelation AguaLArenaNullaryFind AguaLArenaNullaryAppend
 AguaLArenaFingerprintGrowth AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedNameWF AguaLArenaTypedNameStringBytes
 AguaLArenaTypedNameDenotation AguaLArenaNameMemorySyntax
 AguaLTypedNameStringQuery.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaSlots
 AguaLArenaTable AguaLArenaRelation AguaLArenaStoreReadFrame
 AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolGrow0 AguaLArenaPoolReadback
 AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNamePoolBytes
 AguaLArenaNameStringHash AguaLArenaNameStringRecord AguaLArenaNameStringRelation
 AguaLArenaNameNumberRelation AguaLArenaNullaryFind AguaLArenaNullaryAppend
 AguaLArenaFingerprintGrowth AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedNameWF AguaLArenaTypedNameStringBytes
 AguaLArenaTypedNameDenotation AguaLArenaNameMemorySyntax
 AguaLTypedNameStringQuery.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameLiveSliceFrame.
Local Opaque word byte U W add mul sub.

Theorem read_framed_tier_live A D kind schema eq R hash KP m final t tb :
 U t<2 -> StoreReadFrame schema m final ->
 (forall i a,U i<U(count schema m t) -> R m t i a -> R final t i a) ->
 (forall i,hash final t i=hash m t i) ->
 (forall i key,KP m t i key -> KP final t i key) ->
 TierRelation A D kind schema eq R hash KP m t tb ->
 TierRelation A D kind schema eq R hash KP final t tb.
Proof.
 intros Tier Frame RecordsPost Hash KeysPost
  [Count[Cap[Room[Records[Forward[Back[Bounds[Keys Reach]]]]]]]].
 unfold TierRelation;rewrite(read_frame_count _ _ _ Frame t Tier),
  (proj1(read_frame_arrays _ _ _ Frame t)).
 split;[exact Count|split;[exact Cap|split;[exact Room|split]]].
 - intros i a At;apply RecordsPost.
   + apply Z.ltb_lt;exact(name_record_live A(nodes tb)i a _ Count At).
   + exact(Records i a At).
 - split;[exact Forward|split;[exact Back|]].
   unfold SlotsOK;rewrite(read_framed_slot_count _ _ _ _ Frame);split.
   + intros j Inside;rewrite(proj1(read_framed_slot _ _ _ _ _ Frame));exact(Bounds j Inside).
   + split.
     * intros j Inside Live;rewrite(proj1(read_framed_slot _ _ _ _ _ Frame))in Live|-*.
       rewrite(proj2(read_framed_slot _ _ _ _ _ Frame));apply KeysPost,Keys;assumption.
     * intros i Inside;rewrite Hash;destruct(Reach i Inside)as[d[At Path]];exists d;split.
       -- rewrite(proj1(read_framed_slot _ _ _ _ _ Frame));exact At.
       -- intros e Before;rewrite(proj1(read_framed_slot _ _ _ _ _ Frame));exact(Path e Before).
Qed.
Theorem read_framed_store_live A D kind schema eq R hash KP m final on persistent scratch :
 StoreReadFrame schema m final ->
 (forall t i a,U t<2 -> U i<U(count schema m t) -> R m t i a -> R final t i a) ->
 (forall t i,hash final t i=hash m t i) ->
 (forall t i key,KP m t i key -> KP final t i key) ->
 StoreRelation A D kind schema eq R hash KP m on persistent scratch ->
 StoreRelation A D kind schema eq R hash KP final on persistent scratch.
Proof.
 intros Frame Records Hash Keys[[Room Base][Open[Persistent[Scratch[Low High]]]]].
 unfold StoreRelation;rewrite(read_frame_control_size _ _ _ Frame),
  (read_frame_generation _ _ _ Frame),(read_frame_open _ _ _ Frame).
 split;[split;assumption|split;[exact Open|split]].
 - apply(read_framed_tier_live A D kind schema eq R hash KP m final(W 0)persistent
    eq_refl Frame);[intros i a Inside Record;exact(Records(W 0)i a eq_refl Inside Record)|exact(Hash _)|exact(Keys _)|exact Persistent].
 - split.
   + apply(read_framed_tier_live A D kind schema eq R hash KP m final(W 1)scratch
      eq_refl Frame);[intros i a Inside Record;exact(Records(W 1)i a eq_refl Inside Record)|exact(Hash _)|exact(Keys _)|exact Scratch].
   + split;[exact(read_framed_layout _ _ _ _ Frame Low)|exact(read_framed_layout _ _ _ _ Frame High)].
Qed.

Theorem grow0_store_read_frame c m final : PoolGrow0 m final ->
 StoreReadFrame(constructorSchema c)m final.
Proof.
 intro Growth;pose proof(grow0_frame _ _ Growth)as Frame;constructor.
 - exact(copy_frame_sizes _ _ Frame(tier0 1)).
 - exact(copy_frame_controls _ _ Frame(W 62)).
 - exact(copy_frame_controls _ _ Frame(W 1)).
 - intros t Tier;unfold count;apply(copy_frame_controls _ _ Frame).
 - intro t;split;apply(copy_frame_arrays _ _ Frame);
   intro Same;apply(f_equal arr)in Same;destruct c;discriminate.
Qed.
Theorem grow0_constructor_field c m final t i f : PoolGrow0 m final ->
 field(constructorSchema c)final t i f=field(constructorSchema c)m t i f.
Proof.
 intro Growth;exact(read_framed_field _ _ _ _ _ _(grow0_store_read_frame c m final Growth)).
Qed.
Theorem grow0_name_slices m final : PoolGrow0 m final ->
 NameStringSlices m -> NameStringSlices final.
Proof.
 intros Growth Slices t i Tier Inside.
 rewrite(read_frame_count _ _ _(grow0_store_read_frame CStr m final Growth)t Tier)in Inside.
 rewrite !(grow0_constructor_field CStr m final _ _ _ Growth).
 apply(grow0_record_slice m final t _ _ Growth);exact(Slices t i Tier Inside).
Qed.

Theorem grow0_name_string_record m final t i key : PoolOK m -> PoolGrow0 m final ->
 PoolSliceLive m(field(constructorSchema CStr)m t i(W 1))
  (field(constructorSchema CStr)m t i(W 2)) ->
 NameStringRecord m t i key -> NameStringRecord final t i key.
Proof.
 intros Pool Growth Live Record;unfold NameStringRecord in *.
 rewrite !(grow0_constructor_field CStr m final _ _ _ Growth).
 rewrite(grow0_live_bytes m final _ _ Pool Growth Live);exact Record.
Qed.
Theorem grow0_name_string_cons_live m final t i key : PoolOK m -> PoolGrow0 m final ->
 NameStringSlices m -> U t<2 -> U i<U(count(constructorSchema CStr)m t) ->
 NameStringConsRecord m t i key -> NameStringConsRecord final t i key.
Proof.
 intros Pool Growth Slices Tier Inside[Record Hash];split.
 - apply(grow0_name_string_record m final t i key Pool Growth).
   + exact(proj1(Slices t i Tier Inside)).
   + exact Record.
 - rewrite(grow0_constructor_field CStr m final t i(W 3)Growth);exact Hash.
Qed.
Theorem grow0_source_string_record m final t i parent payload :
 PoolOK m -> PoolGrow0 m final -> SourceStringRecord m t i parent payload ->
 SourceStringRecord final t i parent payload.
Proof.
 intros Pool Growth[[Record Hash][Slice Valid]];split.
 - split.
   + exact(grow0_name_string_record m final t i _ Pool Growth(proj1 Slice)Record).
   + rewrite(grow0_constructor_field CStr m final t i(W 3)Growth);exact Hash.
 - split;[|exact Valid].
   rewrite !(grow0_constructor_field CStr m final _ _ _ Growth).
   exact(grow0_record_slice m final t _ _ Growth Slice).
Qed.

Theorem grow0_name_tier_observed rows m final t : U t<2 -> PoolOK m -> PoolGrow0 m final ->
 NameStringSlices m -> NameTierObserved rows m t -> NameTierObserved rows final t.
Proof.
 intros Tier Pool Growth Slices Obs;constructor.
 - rewrite(read_frame_count _ _ _(grow0_store_read_frame CAnon m final Growth)t Tier).
   exact(anon_count _ _ _ Obs).
 - rewrite(read_frame_count _ _ _(grow0_store_read_frame CStr m final Growth)t Tier).
   exact(str_count _ _ _ Obs).
 - rewrite(read_frame_count _ _ _(grow0_store_read_frame CNum m final Growth)t Tier).
   exact(num_count _ _ _ Obs).
 - intros i key Row;apply(grow0_name_string_record m final t i key Pool Growth).
   + assert(Inside:U i<U(count(constructorSchema CStr)m t)).
     { apply Z.ltb_lt;exact(name_record_live (word*list nat)(nodes(strRows rows))i key _
        (str_count _ _ _ Obs)Row). }
     exact(proj1(Slices t i Tier Inside)).
   + exact(str_record _ _ _ Obs i key Row).
 - intros i key Row;unfold NameNumberRecord.
   rewrite !(grow0_constructor_field CNum m final _ _ _ Growth).
   exact(num_record _ _ _ Obs i key Row).
Qed.
Theorem grow0_name_observed graph m final : PoolOK m -> PoolGrow0 m final ->
 NameStringSlices m -> NameObserved graph m -> NameObserved graph final.
Proof.
 intros Pool Growth Slices[Open[Low High]];split.
 - rewrite(copy_frame_controls _ _(grow0_frame _ _ Growth)(W 1));exact Open.
 - split.
   + exact(grow0_name_tier_observed _ m final(W 0)eq_refl Pool Growth Slices Low).
   + exact(grow0_name_tier_observed _ m final(W 1)eq_refl Pool Growth Slices High).
Qed.
Theorem grow0_name_string_store m final on persistent scratch : PoolOK m -> PoolGrow0 m final ->
 NameStringSlices m -> NameStringStore m on persistent scratch ->
 NameStringStore final on persistent scratch.
Proof.
 intros Pool Growth Slices Before;unfold NameStringStore,FingerprintStore in *.
 eapply read_framed_store_live.
 - exact(grow0_store_read_frame CStr m final Growth).
 - intros t i key Tier Inside Record.
   exact(grow0_name_string_cons_live m final t i key Pool Growth Slices Tier Inside Record).
 - intros t i;unfold nameStringStoredHash;exact(grow0_constructor_field CStr m final t i(W 3)Growth).
 - intros t i key Key;unfold nameStringStoredHash in *.
   rewrite(grow0_constructor_field CStr m final t i(W 3)Growth);exact Key.
 - exact Before.
Qed.
Theorem grow0_name_number_store m final on persistent scratch : PoolGrow0 m final ->
 NameNumberStore m on persistent scratch -> NameNumberStore final on persistent scratch.
Proof.
 intros Growth Before;unfold NameNumberStore,FingerprintStore in *.
 eapply read_framed_store_live.
 - exact(grow0_store_read_frame CNum m final Growth).
 - intros t i key Tier Inside Record;unfold NameNumberRecord in *.
   rewrite !(grow0_constructor_field CNum m final _ _ _ Growth);exact Record.
 - intros t i;unfold nameNumberHash;rewrite !(grow0_constructor_field CNum m final _ _ _ Growth);reflexivity.
 - intros t i key Key;unfold nameNumberHash in *.
   rewrite !(grow0_constructor_field CNum m final _ _ _ Growth);exact Key.
 - exact Before.
Qed.
Theorem grow0_name_anon_store m final on persistent scratch : PoolGrow0 m final ->
 NullaryStore unit word NameKind(constructorSchema CAnon)m on persistent scratch ->
 NullaryStore unit word NameKind(constructorSchema CAnon)final on persistent scratch.
Proof.
 intros Growth Before;unfold NullaryStore in *.
 eapply read_framed_store_live.
 - exact(grow0_store_read_frame CAnon m final Growth).
 - intros;exact I.
 - intros;reflexivity.
 - intros t i key Key;exact Key.
 - exact Before.
Qed.
Theorem grow0_name_stores graph m final : PoolOK m -> PoolGrow0 m final ->
 NameStringSlices m -> NameStores graph m -> NameStores graph final /\ NameStringSlices final.
Proof.
 intros Pool Growth Slices[Observed[Anon[Str Num]]];split;[split|exact(grow0_name_slices m final Growth Slices)].
 - exact(grow0_name_observed graph m final Pool Growth Slices Observed).
 - split;[exact(grow0_name_anon_store m final _ _ _ Growth Anon)|split].
   + exact(grow0_name_string_store m final _ _ _ Pool Growth Slices Str).
   + exact(grow0_name_number_store m final _ _ _ Growth Num).
Qed.

Theorem grow0_string_query m final offset length payload : PoolOK m -> PoolGrow0 m final ->
 StringQuery m offset length payload -> StringQuery final offset length payload.
Proof.
 intros Pool Growth[Live[Valid Words]];split.
 - exact(grow0_slice m final offset length Growth Live).
 - split;[exact Valid|rewrite(grow0_live_words m final offset length Pool Growth Live);exact Words].
Qed.
Theorem slkeep_string_query m final offset length payload : PoolOK m -> PoolSlKeep m final ->
 StringQuery m offset length payload -> StringQuery final offset length payload.
Proof.
 intros Pool Keep[Live[Valid Words]];split.
 - exact(proj1(slkeep_live m final Keep offset length Live)).
 - split;[exact Valid|rewrite(slkeep_live_words m final offset length Pool Keep Live);exact Words].
Qed.

(** These are exact option-valued heap readback equations at the same fuel,
    and at the canonical concrete name count plus one.  No successful
    denotation, arbitrary decoder, or post-store relation is a premise. *)
Theorem grow0_name_memory st m final fuel (h:handle NameKind) : NStoreNumbersFit st ->
 PoolOK m -> PoolGrow0 m final -> NameStringSlices m -> NameStores(nStoreGraph st)m ->
 denoteMemorySyntaxName final fuel(encode h)=denoteMemorySyntaxName m fuel(encode h).
Proof.
 intros Fits Pool Growth Slices Stores.
 pose proof(proj1(grow0_name_stores(nStoreGraph st)m final Pool Growth Slices Stores))as After.
 rewrite(n_denote_aux_memory st final fuel h Fits After),(n_denote_aux_memory st m fuel h Fits Stores).
 reflexivity.
Qed.
Theorem grow0_name_memory_canonical st m final h : NStoreNumbersFit st ->
 PoolOK m -> PoolGrow0 m final -> NameStringSlices m -> NameStores(nStoreGraph st)m ->
 denoteMemorySyntaxName final(Datatypes.S(nNodeCount st))(encode h)=nDenote st h.
Proof.
 intros Fits Pool Growth Slices Stores.
 exact(n_denote_memory st final h Fits
  (proj1(grow0_name_stores(nStoreGraph st)m final Pool Growth Slices Stores))).
Qed.

(** The same concrete typed store, not a reinterpreted or scratch-cleared
    store, remains related after pool-only copying.  Retaining WF here is
    literal: every one of its twelve fields is preserved unchanged. *)
Theorem grow0_typed_names hashes st rank m final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 PoolOK m -> PoolGrow0 m final -> NameStringSlices m -> NameStores(nStoreGraph st)m ->
 NWFAt hashes st rank /\ NStoreNumbersFit st /\ NStoreStringsValid st /\
 PoolOK final /\ PoolSlKeep m final /\ NameStores(nStoreGraph st)final /\ NameStringSlices final.
Proof.
 intros WF Fits Strings Pool Growth Slices Stores.
 split;[exact WF|split;[exact Fits|split;[exact Strings|split]]].
 - exact(grow0_pool_ok m final Pool Growth).
 - split;[exact(grow0_slkeep m final Pool Growth)|].
   exact(grow0_name_stores(nStoreGraph st)m final Pool Growth Slices Stores).
Qed.

End AguaLArenaNameLiveSliceFrame.
Print Assumptions AguaLArenaNameLiveSliceFrame.read_framed_store_live.
Print Assumptions AguaLArenaNameLiveSliceFrame.grow0_name_stores.
Print Assumptions AguaLArenaNameLiveSliceFrame.grow0_source_string_record.
Print Assumptions AguaLArenaNameLiveSliceFrame.slkeep_string_query.
Print Assumptions AguaLArenaNameLiveSliceFrame.grow0_typed_names.
Print Assumptions AguaLArenaNameLiveSliceFrame.grow0_name_memory_canonical.
