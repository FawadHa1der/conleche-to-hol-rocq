(** Source-only exact CTL[1] transport for the unchanged full NameStores.
    Both persistent and scratch tables are retained. Only the physical raw
    flag word and the graph's explicit Boolean mode change. The actual store
    bound follows from the original full anonymous-store room clause.

    Pool data/frontiers, valid string queries and existing name-record slices
    are flag-independent and are preserved separately. This does not assert
    CoreModeOK, typed NWF or NPromotionWF for a cleared flag with retained
    scratch rows. Reflagging is not nDropScratch or physical scratch reset. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLCoreGrowth AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
 AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaStoreReflag
 AguaLArenaNullaryAppend AguaLArenaFingerprintGrowth AguaLArenaNameGraph
 AguaLArenaNamePhysical AguaLArenaNamePoolBytes AguaLArenaNameStringRecord
 AguaLArenaNameStringRelation AguaLArenaNameNumberRelation AguaLArenaNameStores
 AguaLArenaNameStoreObservation AguaLArenaNameStringSlices AguaLArenaPool
 AguaLArenaPoolPrefix AguaLArenaPoolReadback AguaLArenaPoolGrow0
 AguaLTypedNameStringQuery AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection.
Import ListNotations X64Words AguaL AguaLCoreGrowth AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
 AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaStoreReflag
 AguaLArenaNullaryAppend AguaLArenaFingerprintGrowth AguaLArenaNameGraph
 AguaLArenaNamePhysical AguaLArenaNamePoolBytes AguaLArenaNameStringRecord
 AguaLArenaNameStringRelation AguaLArenaNameNumberRelation AguaLArenaNameStores
 AguaLArenaNameStoreObservation AguaLArenaNameStringSlices AguaLArenaPool
 AguaLArenaPoolPrefix AguaLArenaPoolReadback AguaLArenaPoolGrow0
 AguaLTypedNameStringQuery AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameReflag.

Definition nameGraphReflag graph on :=
 NameGraph(persistentNames graph)(scratchNames graph)on.
Definition nReflag st on := MakeNStore(nPers st)(nScr st)on.
Local Opaque word byte U W add set64 poolTier poolIndex.

Theorem reflag_pool_low m w : words(reflagMemory m w)(tier0 0)=words m(tier0 0).
Proof. apply reflag_words_other;discriminate. Qed.

Theorem reflag_pool_high m w : words(reflagMemory m w)(Tiered 0 true)=words m(Tiered 0 true).
Proof. apply reflag_words_other;discriminate. Qed.

Theorem reflag_pool_read m w address : poolRead(reflagMemory m w)address=poolRead m address.
Proof.
 apply(name_pool_read_frame m(reflagMemory m w));[apply reflag_pool_low|apply reflag_pool_high].
Qed.

Theorem reflag_name_pool_bytes m w offset length :
 namePoolBytes(reflagMemory m w)offset length=namePoolBytes m offset length.
Proof.
 apply name_pool_bytes_frame;[apply reflag_pool_low|apply reflag_pool_high].
Qed.

Theorem reflag_pool_words_from n m w offset index :
 poolWordsFrom n(reflagMemory m w)offset index=poolWordsFrom n m offset index.
Proof.
 revert index;induction n as[|n IH];intro index;[reflexivity|].
 cbn[poolWordsFrom];rewrite reflag_pool_read,IH;reflexivity.
Qed.

Theorem reflag_pool_words m w offset length :
 poolWords(reflagMemory m w)offset length=poolWords m offset length.
Proof. unfold poolWords;apply reflag_pool_words_from. Qed.

Theorem reflag_pool_top m w : poolTop(reflagMemory m w)=poolTop m.
Proof.
 unfold poolTop;apply reflag_control_other;intro Same.
 apply(f_equal U)in Same;rewrite zero_unsigned,one_unsigned in Same;discriminate.
Qed.

Theorem reflag_pool_saved_top m w : poolSavedTop(reflagMemory m w)=poolSavedTop m.
Proof. unfold poolSavedTop,reflagMemory;apply read_word_set64_other;discriminate. Qed.

Theorem reflag_pool_capacity m w : poolCapacity(reflagMemory m w)=poolCapacity m.
Proof. unfold poolCapacity;rewrite !reflag_size;reflexivity. Qed.

Theorem reflag_pool_ok m w : PoolOK m -> PoolOK(reflagMemory m w).
Proof.
 intro Pool;unfold PoolOK;rewrite reflag_pool_capacity,reflag_pool_top,reflag_pool_saved_top,
   !reflag_size;exact Pool.
Qed.

Theorem reflag_pool_slice m w offset length :
 PoolSliceLive(reflagMemory m w)offset length <-> PoolSliceLive m offset length.
Proof. unfold PoolSliceLive;rewrite reflag_pool_top,reflag_pool_saved_top;reflexivity. Qed.

Theorem reflag_pool_keep m w : PoolSlKeep m(reflagMemory m w).
Proof.
 apply slkeep_pool_frame;[apply reflag_pool_low|apply reflag_pool_high|
   apply reflag_pool_top|apply reflag_pool_saved_top].
Qed.

Theorem reflag_name_string_record m w t i key :
 NameStringConsRecord m t i key -> NameStringConsRecord(reflagMemory m w)t i key.
Proof.
 unfold NameStringConsRecord,NameStringRecord.
 rewrite !(reflag_field(constructorSchema CStr)m w t i _ (constructor_schema_wf CStr)),
   reflag_name_pool_bytes;intro Record;exact Record.
Qed.

Theorem reflag_name_string_hash m w t i :
 nameStringStoredHash(reflagMemory m w)t i=nameStringStoredHash m t i.
Proof. unfold nameStringStoredHash;apply reflag_field;apply constructor_schema_wf. Qed.

Theorem reflag_name_number_record m w t i key :
 NameNumberRecord m t i key -> NameNumberRecord(reflagMemory m w)t i key.
Proof.
 unfold NameNumberRecord.
 rewrite !(reflag_field(constructorSchema CNum)m w t i _ (constructor_schema_wf CNum));
 intro Record;exact Record.
Qed.

Theorem reflag_name_number_hash m w t i :
 nameNumberHash(reflagMemory m w)t i=nameNumberHash m t i.
Proof.
 unfold nameNumberHash;
 rewrite !(reflag_field(constructorSchema CNum)m w t i _ (constructor_schema_wf CNum));reflexivity.
Qed.

Theorem name_stores_flag_bound graph m : NameStores graph m ->
 bound(W 1)(words m(tier0 1))=true.
Proof.
 intros[_[Anon Rest]].
 eapply reflag_store_bound with(schema:=constructorSchema CAnon)(on:=nameScratchOpen graph)
   (persistent:=anonRows(persistentNames graph))(scratch:=anonRows(scratchNames graph));
 [apply constructor_schema_wf|exact Anon].
Qed.

Theorem name_stores_reflag graph m w : NameStores graph m ->
 NameStores(nameGraphReflag graph(negb(eqb w(W 0))))(reflagMemory m w).
Proof.
 intros[_[Anon[Str Num]]];apply name_stores_join;
 cbn[nameGraphReflag nameScratchOpen persistentNames scratchNames].
 - unfold NullaryStore.
   eapply exact_reflag_store with(on:=nameScratchOpen graph).
   + apply constructor_schema_wf.
   + intros;exact I.
   + intros;reflexivity.
   + intros;assumption.
   + exact Anon.
 - unfold NameStringStore,FingerprintStore.
   eapply exact_reflag_store with(on:=nameScratchOpen graph).
   + apply constructor_schema_wf.
   + intros t i key Record;exact(reflag_name_string_record m w t i key Record).
   + intros t i;apply reflag_name_string_hash.
   + intros t i key Key;rewrite reflag_name_string_hash;exact Key.
   + exact Str.
 - unfold NameNumberStore,FingerprintStore.
   eapply exact_reflag_store with(on:=nameScratchOpen graph).
   + apply constructor_schema_wf.
   + intros t i key Record;exact(reflag_name_number_record m w t i key Record).
   + intros t i;apply reflag_name_number_hash.
   + intros t i key Key;rewrite reflag_name_number_hash;exact Key.
   + exact Num.
Qed.

(** Existing slice validity depends on counts at the two real tiers, record
    fields, CTL[0], PT0[0], and pool contents. It does not read CTL[1]. *)
Theorem name_string_slices_reflag m w : NameStringSlices m -> NameStringSlices(reflagMemory m w).
Proof.
 intros Slices t i Tier Inside.
 pose proof(tier_small_cases t Tier)as Cases.
 rewrite(reflag_count(constructorSchema CStr)m w t(constructor_schema_wf CStr)Cases)in Inside.
 rewrite !(reflag_field(constructorSchema CStr)m w t i _ (constructor_schema_wf CStr)).
 apply(proj2(record_slice_congr m(reflagMemory m w)t _ _
   (reflag_pool_top m w)(reflag_pool_saved_top m w))).
 exact(Slices t i Tier Inside).
Qed.

Theorem string_query_reflag m w offset length payload :
 StringQuery m offset length payload -> StringQuery(reflagMemory m w)offset length payload.
Proof.
 unfold StringQuery;rewrite reflag_pool_slice,reflag_pool_words;intro Query;exact Query.
Qed.

Theorem name_context_reflag graph m w offset length payload :
 NameStores graph m -> NameStringSlices m -> StringQuery m offset length payload ->
 NameStores(nameGraphReflag graph(negb(eqb w(W 0))))(reflagMemory m w) /\
 NameStringSlices(reflagMemory m w) /\ StringQuery(reflagMemory m w)offset length payload /\
 scratchFlag(reflagMemory m w)=w /\ PoolSlKeep m(reflagMemory m w).
Proof.
 intros Stores Slices Query;split;[apply name_stores_reflag;exact Stores|].
 split;[apply name_string_slices_reflag;exact Slices|].
 split;[apply string_query_reflag;exact Query|split].
 - unfold scratchFlag;apply reflag_flag_read;exact(name_stores_flag_bound graph m Stores).
 - apply reflag_pool_keep.
Qed.

(** Flag-only typed image. Both concrete tables are retained even when off;
    unlike nDropScratch/nEnableScratch, this definition clears no rows. *)
Theorem n_reflag_tables st on : nPers(nReflag st on)=nPers st /\
 nScr(nReflag st on)=nScr st /\ nScratchOn(nReflag st on)=on.
Proof. repeat split;reflexivity. Qed.

Theorem n_reflag_graph st on : nStoreGraph(nReflag st on)=nameGraphReflag(nStoreGraph st)on.
Proof. reflexivity. Qed.

Theorem n_reflag_restore st on : nReflag(nReflag st on)(nScratchOn st)=st.
Proof. destruct st;reflexivity. Qed.

Theorem n_reflag_persistent_derived st on h : persistent h=true ->
 nStoreDerived(nReflag st on)h=nStoreDerived st h.
Proof. intro Pers;unfold nStoreDerived,nReflag;cbn[nPers nScr nScratchOn];rewrite Pers;reflexivity. Qed.

Theorem typed_name_stores_reflag st m w : NameStores(nStoreGraph st)m ->
 NameStores(nStoreGraph(nReflag st(negb(eqb w(W 0)))))(reflagMemory m w).
Proof. rewrite n_reflag_graph;apply name_stores_reflag. Qed.

End AguaLArenaNameReflag.
Print Assumptions AguaLArenaNameReflag.name_stores_flag_bound.
Print Assumptions AguaLArenaNameReflag.name_stores_reflag.
Print Assumptions AguaLArenaNameReflag.name_context_reflag.
Print Assumptions AguaLArenaNameReflag.typed_name_stores_reflag.
