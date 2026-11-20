(** Pool hydration preserves every existing complete CLevels hash-cons store
    and metadata column. Live slice bounds justify semantic key preservation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolPrefix
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListPoolBounded AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame AguaLFrontStringStoreFrame AguaLFrontStringLevelFrame.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolPrefix
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListPoolBounded AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame AguaLFrontStringStoreFrame AguaLFrontStringLevelFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniverseListStoreFrame.
Local Opaque U W.
Theorem universe_list_store_pool_frame m final on persistent scratch:
 StringWriteFrame m final->PoolPrefixAgree m final(poolTop m)->UniverseListPoolBounded m->
 UniverseListStore m on persistent scratch->UniverseListStore final on persistent scratch.
Proof.
 intros Frame Prefix Bounds Store;eapply string_frame_store;[exact Frame| | | |exact Store].
 - intros t i key Tier Index[Record Hash];unfold UniverseListConsRecord,universeListRecord in *.
   rewrite !(string_constructor_field CLevels m final t i _ Frame).
   rewrite(pool_words_prefix m final(poolTop m)_ _ Prefix(Bounds t i Tier Index));auto.
 - intros t i;unfold universeListStoredHash;apply string_constructor_field;exact Frame.
 - intros t i key;unfold universeListStoredHash;rewrite(string_constructor_field CLevels m final t i _ Frame);auto.
Qed.
Theorem universe_list_columns_pool_frame m final on persistent scratch:
 StringWriteFrame m final->PoolPrefixAgree m final(poolTop m)->UniverseListPoolBounded m->
 UniverseListColumns m on persistent scratch->UniverseListColumns final on persistent scratch.
Proof.
 intros Frame Prefix Bounds[Store[P S]];split.
 - eapply universe_list_store_pool_frame;eassumption.
 - split;eapply string_derived_column;try discriminate;eassumption.
Qed.
End AguaLFrontUniverseListStoreFrame.
Print Assumptions AguaLFrontUniverseListStoreFrame.universe_list_columns_pool_frame.
