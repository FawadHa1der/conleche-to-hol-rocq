(** Existing CLevels records are backed by previously allocated pool slices.
    This live-record bound starts empty and is preserved by pool appends. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaColumns
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaPoolPrefix AguaLArenaInitialStorage
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaColumns
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaPoolPrefix AguaLArenaInitialStorage
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListPoolBounded.
Definition UniverseListPoolBounded m:=forall t i,U t<2->U i<U(count(constructorSchema CLevels)m t)->
 U(field(constructorSchema CLevels)m t i(W 0))+U(field(constructorSchema CLevels)m t i(W 1))<=U(poolTop m).
Local Opaque U W.
Theorem empty_universe_list_columns m:EmptyConstructorStores m->UniverseListColumns m false
 (persistentUniverseLists emptyUniverseListGraph)(scratchUniverseLists emptyUniverseListGraph).
Proof. intro Empty;split;[exact(Empty CLevels _ _ _ _ _ _)|split;apply column_empty]. Qed.
Theorem empty_universe_list_pool_bounded m:EmptyConstructorStores m->UniverseListPoolBounded m.
Proof.
 intro Empty;pose proof(proj1(empty_universe_list_columns m Empty))as Store.
 pose proof(universe_list_store_observed emptyUniverseListGraph m Store)as[_[Low High]].
 intros t i Tier Index.
 assert(T:t=W 0\/t=W 1).
 { assert(Cases:U t=0\/U t=1)by(pose proof(U_range t);lia);destruct Cases as[Case|Case];[left|right];apply U_injective;exact Case. }
 destruct T as[Same|Same];subst t.
 - pose proof(universe_list_count _ _ _ Low)as Count;change(U(count(constructorSchema CLevels)m(W 0))=0)in Count;rewrite Count in Index;pose proof(U_range i);lia.
 - pose proof(universe_list_count _ _ _ High)as Count;change(U(count(constructorSchema CLevels)m(W 1))=0)in Count;rewrite Count in Index;pose proof(U_range i);lia.
Qed.
Theorem universe_list_pool_bounded_frame m final:StringWriteFrame m final->U(poolTop m)<=U(poolTop final)->
 UniverseListPoolBounded m->UniverseListPoolBounded final.
Proof.
 intros Frame Top Bounds t i Tier Index;rewrite(string_constructor_count CLevels m final t Tier Frame)in Index.
 rewrite !(string_constructor_field CLevels m final t i _ Frame);specialize(Bounds t i Tier Index);lia.
Qed.
Theorem pool_words_prefix m final top offset length:PoolPrefixAgree m final top->U offset+U length<=U top->
 poolWords final offset length=poolWords m offset length.
Proof.
 intros Prefix Bound;apply nat_words_injective;rewrite <- !name_pool_bytes_words;apply(name_pool_bytes_prefix m final top offset length Prefix Bound).
Qed.
End AguaLArenaUniverseListPoolBounded.
Print Assumptions AguaLArenaUniverseListPoolBounded.empty_universe_list_pool_bounded.
Print Assumptions AguaLArenaUniverseListPoolBounded.universe_list_pool_bounded_frame.
