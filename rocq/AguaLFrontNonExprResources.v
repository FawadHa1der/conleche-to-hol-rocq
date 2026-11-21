(** The name/level-only footprint preserves every concrete resource needed
    for subsequent constants and literals, including full list/constant stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolReadback
 AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaColumns AguaLArenaColumnAppend
 AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLFrontConstantPrefixFrame AguaLFrontConstantLiteralFrame AguaLFrontNonExprFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolReadback
 AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaColumns AguaLArenaColumnAppend
 AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLFrontConstantPrefixFrame AguaLFrontConstantLiteralFrame AguaLFrontNonExprFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNonExprResources.
Theorem nonexpr_pool m final:NonExprFrame m final->PoolOK m->PoolOK final.
Proof.
 intros Frame Pool;unfold PoolOK,poolCapacity,poolSavedTop in *;rewrite(nonexpr_top _ _ Frame).
 rewrite(read_frame_control_size _ _ _(nonexpr_store _ _ Frame CLit(or_introl eq_refl))).
 unfold readWord;rewrite !(nonexpr_arrays _ _ Frame)by(cbn[arr tier0 tierA];tauto);exact Pool.
Qed.
Theorem nonexpr_literals m final:NonExprFrame m final->LiteralPoolBounded m->LiteralPoolBounded final.
Proof. intro Frame;apply read_frame_literal_bound;[exact(nonexpr_store _ _ Frame CLit(or_introl eq_refl))|exact(nonexpr_top _ _ Frame)]. Qed.
Theorem nonexpr_list_bounds m final:NonExprFrame m final->UniverseListPoolBounded m->UniverseListPoolBounded final.
Proof.
 intros Frame Bounds;pose proof(nonexpr_store _ _ Frame CLevels(or_intror eq_refl))as Read.
 intros t i Tier Index;rewrite(read_frame_count _ _ _ Read t Tier)in Index.
 rewrite !(read_framed_field _ m final t i _ Read),(nonexpr_top _ _ Frame);exact(Bounds t i Tier Index).
Qed.
Theorem nonexpr_list_store m final on persistent scratch:NonExprFrame m final->
 UniverseListStore m on persistent scratch->UniverseListStore final on persistent scratch.
Proof.
 intros Frame Store;pose proof(nonexpr_store _ _ Frame CLevels(or_intror eq_refl))as Read.
 assert(Pool:forall o l,poolWords final o l=poolWords m o l).
 { intros o l;apply pool_words_arrays_frame;apply(nonexpr_arrays _ _ Frame);left;reflexivity. }
 eapply read_framed_store;[exact Read| | | |exact Store].
 - intros t i key;unfold UniverseListConsRecord,universeListRecord;rewrite !(read_framed_field _ m final t i _ Read),Pool;auto.
 - intros t i;unfold universeListStoredHash;apply read_framed_field;exact Read.
 - intros t i key;unfold universeListStoredHash;rewrite(read_framed_field _ m final t i _ Read);auto.
Qed.
Theorem nonexpr_list_columns m final on persistent scratch:NonExprFrame m final->
 UniverseListColumns m on persistent scratch->UniverseListColumns final on persistent scratch.
Proof.
 intros Frame[Store[P S]];split;[eapply nonexpr_list_store;eassumption|].
 split;eapply column_observe;[|exact P| |exact S];apply(nonexpr_arrays _ _ Frame);right;left;reflexivity.
Qed.
Theorem nonexpr_constants graph m final:NonExprFrame m final->ConstExprStore graph m->ConstExprStore graph final.
Proof.
 intros Frame Store;apply read_framed_packed_column with(m:=m);[exact(nonexpr_store _ _ Frame CConst(or_introl eq_refl))| |exact Store].
 intro t;apply(nonexpr_arrays _ _ Frame);right;right;right;left;reflexivity.
Qed.
End AguaLFrontNonExprResources.
Print Assumptions AguaLFrontNonExprResources.nonexpr_list_columns.
Print Assumptions AguaLFrontNonExprResources.nonexpr_constants.
