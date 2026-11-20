(** Defined physical universe-list reads equal the finite graph on both
    successful and rejected handles, including closed scratch tiers. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaLevelPhysical AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaLevelPhysical AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListReadback.
Local Opaque U W.
Theorem universe_list_row_readback rows m t i:UniverseListTierObserved rows m t->
 physicalUniverseListRecord m t i=nth_error(nodes rows)(Z.to_nat(U i)).
Proof.
 intros[Count Fields];unfold physicalUniverseListRecord.
 destruct(nth_error(nodes rows)(Z.to_nat(U i)))as[key|]eqn:Row.
 - assert(Inside:(Z.to_nat(U i)<List.length(nodes rows))%nat)by(apply nth_error_Some;rewrite Row;discriminate).
   assert(Bound:(U i<?U(count(constructorSchema CLevels)m t))=true)by(apply Z.ltb_lt;rewrite Count;pose proof(U_range i);lia).
   rewrite Bound,(Fields _ _ Row);reflexivity.
 - apply nth_error_None in Row.
   assert(Bound:(U i<?U(count(constructorSchema CLevels)m t))=false)by(apply Z.ltb_ge;rewrite Count;pose proof(U_range i);lia).
   rewrite Bound;reflexivity.
Qed.
Theorem observed_universe_list_tier graph m t:UniverseListsObserved graph m->U t<2->
 UniverseListTierObserved(universeListRowsAt graph(U t))m t.
Proof. intros[_[P S]]T;destruct(tier_word_cases t T)as[E|E];subst t;[exact P|exact S]. Qed.
Theorem universe_list_view_readback graph m h:UniverseListsObserved graph m->physicalUniverseListView m h=universeListView graph h.
Proof.
 intro Obs;unfold physicalUniverseListView,universeListView;rewrite(proj1 Obs).
 destruct(U h<?hmodulus);[|reflexivity].
 destruct((tier(@decode LevelsKind h)=?0)||universeListsOpen graph);[|reflexivity].
 pose proof(handle_tier_bound LevelsKind(decode h))as T.
 pose proof(handle_index_bound LevelsKind(decode h))as I.
 assert(TW:U(W(tier(@decode LevelsKind h)))=tier(@decode LevelsKind h)).
 { rewrite U_W;apply Z.mod_small;unfold wordModulus;lia. }
 assert(IW:U(W(index(@decode LevelsKind h)))=index(@decode LevelsKind h)).
 { rewrite U_W;apply Z.mod_small;destruct(isWide(@decode LevelsKind h))in I;unfold wordModulus;lia. }
 pose proof(observed_universe_list_tier graph m(W(tier(@decode LevelsKind h)))Obs ltac:(rewrite TW;lia))as Rows.
 rewrite TW in Rows;destruct(isWide(@decode LevelsKind h));[reflexivity|].
 destruct(tag(@decode LevelsKind h)=?0);[|reflexivity].
 rewrite(universe_list_row_readback _ _ _ _ Rows),IW;reflexivity.
Qed.
End AguaLArenaUniverseListReadback.
Print Assumptions AguaLArenaUniverseListReadback.universe_list_view_readback.
