(** The real expression-ID writer preserves complete universe-list storage,
    physical list readback and all allocation bounds used by constants. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaColumns AguaLArenaColumnAppend
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaStoreReadFrame AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListSyntax AguaLArenaUniverseListMemoryExtension AguaLArenaNameLevelState AguaLArenaLiteralPoolBounded
 AguaLFrontExprIdFrame AguaLFrontConstantLiteralFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaColumns AguaLArenaColumnAppend
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaStoreReadFrame AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListSyntax AguaLArenaUniverseListMemoryExtension AguaLArenaNameLevelState AguaLArenaLiteralPoolBounded
 AguaLFrontExprIdFrame AguaLFrontConstantLiteralFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontExprIdListFrame.
Theorem expr_id_nonfront_array m final a:FrontExprIdFrame m final->arr a<>66%nat->arr a<>74%nat->a<>tier0 1->
 words final a=words m a.
Proof.
 intros Frame Dense Sparse Control;apply(front_expr_id_arrays _ _ Frame);[unfold FrontExprIdArray;cbn[In];intuition congruence|exact Control].
Qed.
Theorem expr_id_pool_top m final:FrontExprIdFrame m final->poolTop final=poolTop m.
Proof. intro Frame;unfold poolTop;apply(front_expr_id_control _ _ Frame);unfold FrontExprIdCounter;cbn[In];intuition discriminate. Qed.
Theorem expr_id_list_store m final on persistent scratch:FrontExprIdFrame m final->
 UniverseListStore m on persistent scratch->UniverseListStore final on persistent scratch.
Proof.
 intros Frame Store;pose proof(front_expr_id_store_frame CLevels m final Frame)as Read.
 assert(Pool:forall o l,poolWords final o l=poolWords m o l).
 { intros o l;apply pool_words_arrays_frame;apply expr_id_nonfront_array;try exact Frame;discriminate. }
 eapply read_framed_store;[exact Read| | | |exact Store].
 - intros t i key;unfold UniverseListConsRecord,universeListRecord;rewrite !(read_framed_field _ m final t i _ Read),Pool;auto.
 - intros t i;unfold universeListStoredHash;apply read_framed_field;exact Read.
 - intros t i key;unfold universeListStoredHash;rewrite(read_framed_field _ m final t i _ Read);auto.
Qed.
Theorem expr_id_list_columns m final on persistent scratch:FrontExprIdFrame m final->
 UniverseListColumns m on persistent scratch->UniverseListColumns final on persistent scratch.
Proof.
 intros Frame[Store[P S]];split;[eapply expr_id_list_store;eassumption|].
 split;eapply column_observe;[|exact P| |exact S];apply expr_id_nonfront_array;try exact Frame;try discriminate;intro E;apply(f_equal arr)in E;discriminate.
Qed.
Theorem expr_id_list_bounded m final:FrontExprIdFrame m final->UniverseListPoolBounded m->UniverseListPoolBounded final.
Proof.
 intros Frame Bounds;pose proof(front_expr_id_store_frame CLevels m final Frame)as Read.
 intros t i Tier Index;rewrite(read_frame_count _ _ _ Read t Tier)in Index.
 rewrite !(read_framed_field _ m final t i _ Read),(expr_id_pool_top m final Frame);exact(Bounds t i Tier Index).
Qed.
Theorem expr_id_literal_bounded m final:FrontExprIdFrame m final->LiteralPoolBounded m->LiteralPoolBounded final.
Proof. intro Frame;apply read_frame_literal_bound;[exact(front_expr_id_store_frame CLit m final Frame)|exact(expr_id_pool_top m final Frame)]. Qed.
Theorem expr_id_list_meaning graph names levels m final nf lf h us:
 FrontExprIdFrame m final->NameLevelState names levels m->
 UniverseListColumns m(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)->
 denoteMemoryUniverseList levels m nf lf h=Some us->denoteMemoryUniverseList levels final nf lf h=Some us.
Proof.
 intros Frame State Store Read;pose proof(expr_id_list_columns _ _ _ _ _ Frame Store)as FinalStore.
 pose proof(front_expr_id_shared_state names levels m final Frame State)as FinalState.
 exact(memory_universe_list_extend names levels graph graph m final nf lf nf lf(state_names _ _ _ State)(state_names _ _ _ FinalState)
 (universe_list_store_observed graph m(proj1 Store))(universe_list_store_observed graph final(proj1 FinalStore))
 (fun _ _ H=>H)(Nat.le_refl _)(Nat.le_refl _)h us Read).
Qed.
End AguaLFrontExprIdListFrame.
Print Assumptions AguaLFrontExprIdListFrame.expr_id_list_columns.
Print Assumptions AguaLFrontExprIdListFrame.expr_id_list_meaning.
