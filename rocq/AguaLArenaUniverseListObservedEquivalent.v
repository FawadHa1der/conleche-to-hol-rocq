(** Two list graphs represented by the same physical pool have identical
    handle views. No choice of a hidden logical graph changes the readback. *)
From ConLeche Require Import AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListReadback.
Import AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListReadback.
Unset Implicit Arguments.
Module AguaLArenaUniverseListObservedEquivalent.
Theorem observed_universe_list_views graph graph' m:
 UniverseListsObserved graph m->UniverseListsObserved graph' m->
 forall h,universeListView graph h=universeListView graph' h.
Proof.
 intros Before After h;rewrite <-(universe_list_view_readback graph m h Before),
 <-(universe_list_view_readback graph' m h After);reflexivity.
Qed.
Theorem observed_universe_list_extend graph graph' m:
 UniverseListsObserved graph m->UniverseListsObserved graph' m->UniverseListViewsExtend graph graph'.
Proof.
 intros Before After h value Read;rewrite <-(observed_universe_list_views graph graph' m Before After h);exact Read.
Qed.
End AguaLArenaUniverseListObservedEquivalent.
Print Assumptions AguaLArenaUniverseListObservedEquivalent.observed_universe_list_extend.
