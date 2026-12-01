(** Actual reset retains the allocated pool and all live constructor slice
    bounds, including names, literals and universe lists. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListRelation AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded
 AguaLArenaUniverseListPoolBounded AguaLArenaStoreReadFrame AguaLFrontResetCode AguaLFrontResetFrame AguaLFrontResetStores.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListRelation AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded
 AguaLArenaUniverseListPoolBounded AguaLArenaStoreReadFrame AguaLFrontResetCode AguaLFrontResetFrame AguaLFrontResetStores.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontResetPool.
Lemma reset_read_array m a i:a<>tier0 1->readWord(frontResetMemory m)a i=readWord m a i.
Proof. intro Other;unfold readWord;rewrite reset_arrays by exact Other;reflexivity. Qed.
Lemma reset_pool_top m:poolTop(frontResetMemory m)=poolTop m.
Proof. unfold poolTop;apply reset_other_control;unfold ResetControl;simpl;intuition discriminate. Qed.
Lemma reset_pool_read m address:poolRead(frontResetMemory m)address=poolRead m address.
Proof. unfold poolRead;apply reset_read_array;intro Same;apply(f_equal arr)in Same;discriminate. Qed.
Lemma reset_pool_words m o l:poolWords(frontResetMemory m)o l=poolWords m o l.
Proof. apply pool_words_arrays_frame;apply reset_arrays;discriminate. Qed.
Theorem reset_pool_ready m:PoolOK m->PoolOK(frontResetMemory m).
Proof.
 intro Ready;unfold PoolOK;rewrite reset_pool_top;unfold poolCapacity,poolSavedTop.
 rewrite !reset_size,reset_read_array by discriminate;exact Ready.
Qed.
Theorem reset_pool_slice_bounds c first second m:
 (forall t i,U t<2->U i<U(count(constructorSchema c)m t)->
 U(field(constructorSchema c)m t i first)+U(field(constructorSchema c)m t i second)<=U(poolTop m))->
 forall t i,U t<2->U i<U(count(constructorSchema c)(frontResetMemory m)t)->
 U(field(constructorSchema c)(frontResetMemory m)t i first)+U(field(constructorSchema c)(frontResetMemory m)t i second)<=U(poolTop(frontResetMemory m)).
Proof.
 intros Bounds t i Tier Index;pose proof(reset_store_read c m)as Frame.
 rewrite(read_frame_count _ _ _ Frame t Tier)in Index.
 rewrite !(read_framed_field _ _ _ t i _ Frame),reset_pool_top;exact(Bounds t i Tier Index).
Qed.
Theorem reset_name_pool_bound m:NamePoolBounded m->NamePoolBounded(frontResetMemory m).
Proof. intro Before;exact(reset_pool_slice_bounds CStr(W 1)(W 2)m Before). Qed.
Theorem reset_literal_pool_bound m:LiteralPoolBounded m->LiteralPoolBounded(frontResetMemory m).
Proof. intro Before;exact(reset_pool_slice_bounds CLit(W 1)(W 2)m Before). Qed.
Theorem reset_universe_pool_bound m:UniverseListPoolBounded m->UniverseListPoolBounded(frontResetMemory m).
Proof. intro Before;exact(reset_pool_slice_bounds CLevels(W 0)(W 1)m Before). Qed.
End AguaLFrontResetPool.
Print Assumptions AguaLFrontResetPool.reset_pool_ready.
Print Assumptions AguaLFrontResetPool.reset_universe_pool_bound.
