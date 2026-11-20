(** The seven-constructor footprint preserves every concrete resource needed
    for subsequent constants and literals, including full list/constant stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolReadback
 AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaColumns AguaLArenaColumnAppend
 AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLFrontConstantPrefixFrame AguaLFrontConstantLiteralFrame AguaLFrontSevenAuxiliaryFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolReadback
 AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaColumns AguaLArenaColumnAppend
 AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLFrontConstantPrefixFrame AguaLFrontConstantLiteralFrame AguaLFrontSevenAuxiliaryFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSevenAuxiliaryResources.
Theorem auxiliary_pool m final:SevenAuxiliaryFrame m final->PoolOK m->PoolOK final.
Proof.
 intros Frame Pool;unfold PoolOK,poolCapacity,poolSavedTop in *;rewrite(auxiliary_top _ _ Frame).
 rewrite(read_frame_control_size _ _ _(auxiliary_store _ _ Frame CLit(or_introl eq_refl))).
 unfold readWord;rewrite !(auxiliary_arrays _ _ Frame)by(cbn[arr tier0 tierA];tauto);exact Pool.
Qed.
Theorem auxiliary_names m final:SevenAuxiliaryFrame m final->NamePoolBounded m->NamePoolBounded final.
Proof.
 intros Frame Bounds;pose proof(auxiliary_store _ _ Frame CStr(or_intror(or_intror(or_intror eq_refl))))as Read.
 intros t i Tier Index;rewrite(read_frame_count _ _ _ Read t Tier)in Index.
 rewrite !(read_framed_field _ m final t i _ Read),(auxiliary_top _ _ Frame);exact(Bounds t i Tier Index).
Qed.
Theorem auxiliary_literals m final:SevenAuxiliaryFrame m final->LiteralPoolBounded m->LiteralPoolBounded final.
Proof. intro Frame;apply read_frame_literal_bound;[exact(auxiliary_store _ _ Frame CLit(or_introl eq_refl))|exact(auxiliary_top _ _ Frame)]. Qed.
Theorem auxiliary_list_bounds m final:SevenAuxiliaryFrame m final->UniverseListPoolBounded m->UniverseListPoolBounded final.
Proof.
 intros Frame Bounds;pose proof(auxiliary_store _ _ Frame CLevels(or_intror(or_intror(or_introl eq_refl))))as Read.
 intros t i Tier Index;rewrite(read_frame_count _ _ _ Read t Tier)in Index.
 rewrite !(read_framed_field _ m final t i _ Read),(auxiliary_top _ _ Frame);exact(Bounds t i Tier Index).
Qed.
Theorem auxiliary_list_store m final on persistent scratch:SevenAuxiliaryFrame m final->
 UniverseListStore m on persistent scratch->UniverseListStore final on persistent scratch.
Proof.
 intros Frame Store;pose proof(auxiliary_store _ _ Frame CLevels(or_intror(or_intror(or_introl eq_refl))))as Read.
 assert(Pool:forall o l,poolWords final o l=poolWords m o l).
 { intros o l;apply pool_words_arrays_frame;apply(auxiliary_arrays _ _ Frame);left;reflexivity. }
 eapply read_framed_store;[exact Read| | | |exact Store].
 - intros t i key;unfold UniverseListConsRecord,universeListRecord;rewrite !(read_framed_field _ m final t i _ Read),Pool;auto.
 - intros t i;unfold universeListStoredHash;apply read_framed_field;exact Read.
 - intros t i key;unfold universeListStoredHash;rewrite(read_framed_field _ m final t i _ Read);auto.
Qed.
Theorem auxiliary_list_columns m final on persistent scratch:SevenAuxiliaryFrame m final->
 UniverseListColumns m on persistent scratch->UniverseListColumns final on persistent scratch.
Proof.
 intros Frame[Store[P S]];split;[eapply auxiliary_list_store;eassumption|].
 split;eapply column_observe;[|exact P| |exact S];apply(auxiliary_arrays _ _ Frame);right;left;reflexivity.
Qed.
Theorem auxiliary_constants graph m final:SevenAuxiliaryFrame m final->ConstExprStore graph m->ConstExprStore graph final.
Proof.
 intros Frame Store;apply read_framed_packed_column with(m:=m);[exact(auxiliary_store _ _ Frame CConst(or_intror(or_introl eq_refl)))| |exact Store].
 intro t;apply(auxiliary_arrays _ _ Frame);right;right;left;reflexivity.
Qed.
End AguaLFrontSevenAuxiliaryResources.
Print Assumptions AguaLFrontSevenAuxiliaryResources.auxiliary_list_columns.
Print Assumptions AguaLFrontSevenAuxiliaryResources.auxiliary_constants.
