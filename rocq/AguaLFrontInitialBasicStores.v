(** Empty complete stores for every connected expression constructor are
    derived from the actual checked arena initialization. *)
From ConLeche Require Import AguaLArenaSchemas AguaLArenaInitialStorage AguaLArenaExprGraph AguaLArenaExprPackedUpdate
 AguaLArenaInitialSortStore AguaLFrontBasicExprStores.
Import AguaLArenaSchemas AguaLArenaInitialStorage AguaLArenaExprGraph AguaLArenaExprPackedUpdate
 AguaLArenaInitialSortStore AguaLFrontBasicExprStores.
Unset Implicit Arguments.
Module AguaLFrontInitialBasicStores.
Theorem empty_basic_stores m:EmptyConstructorStores m->BasicExprStores emptyExprGraph m.
Proof.
 intro Stores;constructor.
 - exact(Stores CBVar _ _ _ _ _ _).
 - apply empty_sort_store;exact Stores.
 - intro k;destruct k;first[exact(Stores CApp _ _ _ _ _ _)|exact(Stores CLam _ _ _ _ _ _)|exact(Stores CForall _ _ _ _ _ _)].
Qed.
End AguaLFrontInitialBasicStores.
