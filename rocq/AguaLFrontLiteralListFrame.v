(** Literal record/fingerprint writes preserve complete list stores and their
    concrete name/level interpretation in the final heap. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaColumns AguaLArenaColumnAppend
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaStoreReadFrame AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedPool AguaLArenaConstructorReadFrame
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListSyntax
 AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension
 AguaLFrontLiteralConstructorStores.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaColumns AguaLArenaColumnAppend
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaStoreReadFrame AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedPool AguaLArenaConstructorReadFrame
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListSyntax
 AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension
 AguaLFrontLiteralConstructorStores.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLiteralListFrame.
Theorem literal_list_read_frame m final:ConstructorFrame CLit m final->StoreReadFrame(constructorSchema CLevels)m final.
Proof. intro Frame;apply constructor_read_frame with(c:=CLit);[discriminate|exact Frame]. Qed.
Theorem literal_list_store m final on persistent scratch:ConstructorFrame CLit m final->
 UniverseListStore m on persistent scratch->UniverseListStore final on persistent scratch.
Proof.
 intros Frame Store;pose proof(literal_list_read_frame m final Frame)as Read.
 assert(Pool:forall o l,poolWords final o l=poolWords m o l).
 { intros o l;apply pool_words_arrays_frame;apply(frame_arrays _ _ _ _ _ Frame);discriminate. }
 eapply read_framed_store;[exact Read| | | |exact Store].
 - intros t i key;unfold UniverseListConsRecord,universeListRecord;
   rewrite !(read_framed_field _ m final t i _ Read),Pool;auto.
 - intros t i;unfold universeListStoredHash;apply read_framed_field;exact Read.
 - intros t i key;unfold universeListStoredHash;rewrite(read_framed_field _ m final t i _ Read);auto.
Qed.
Theorem literal_list_columns m final on persistent scratch:ConstructorFrame CLit m final->
 UniverseListColumns m on persistent scratch->UniverseListColumns final on persistent scratch.
Proof.
 intros Frame[Store[P S]];split;[eapply literal_list_store;eassumption|].
 split;eapply column_observe;[|exact P| |exact S];apply(frame_arrays _ _ _ _ _ Frame);discriminate.
Qed.
Theorem literal_list_bounded m final:ConstructorFrame CLit m final->UniverseListPoolBounded m->UniverseListPoolBounded final.
Proof.
 intros Frame Bounds;pose proof(literal_list_read_frame m final Frame)as Read.
 intros t i Tier Index;rewrite(read_frame_count _ _ _ Read t Tier)in Index.
 unfold poolTop;rewrite !(read_framed_field _ m final t i _ Read),(protected_pool_top CLit m final Frame);exact(Bounds t i Tier Index).
Qed.
Theorem literal_list_meaning graph names levels m final nf lf h us:
 ConstructorFrame CLit m final->NameLevelState names levels m->
 UniverseListColumns m(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)->
 denoteMemoryUniverseList levels m nf lf h=Some us->denoteMemoryUniverseList levels final nf lf h=Some us.
Proof.
 intros Frame State Store Meaning;pose proof(literal_list_columns _ _ _ _ _ Frame Store)as FinalStore.
 pose proof(literal_name_level_state names levels m final Frame State)as FinalState.
 rewrite(universe_list_syntax_readback graph levels m nf lf h(universe_list_store_observed graph m(proj1 Store)))in Meaning.
 rewrite(universe_list_syntax_readback graph levels final nf lf h(universe_list_store_observed graph final(proj1 FinalStore))).
 eapply universe_list_syntax_extend;[intros h' words Read;exact Read| |exact Meaning].
 exact(memory_level_fuel_frame names levels m final nf lf nf lf(state_names _ _ _ State)(state_names _ _ _ FinalState)(Nat.le_refl _)(Nat.le_refl _)).
Qed.
End AguaLFrontLiteralListFrame.
Print Assumptions AguaLFrontLiteralListFrame.literal_list_columns.
Print Assumptions AguaLFrontLiteralListFrame.literal_list_meaning.
