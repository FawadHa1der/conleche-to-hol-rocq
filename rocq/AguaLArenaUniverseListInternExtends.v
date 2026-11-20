(** The independent persistent-first list intern preserves existing nodes
    and places the returned sequence in a tier that is available for reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaUniverseListRecord AguaLArenaUniverseListInternModel.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaUniverseListRecord AguaLArenaUniverseListInternModel.
Unset Implicit Arguments.
Module AguaLArenaUniverseListInternExtends.
Theorem universe_list_intern_extends key dd on persistent scratch:
 let '(_,persistent',scratch'):=universeListInternModel key dd on persistent scratch in
 NodesExtend(list word)(handle LevelsKind)word persistent persistent' /\NodesExtend(list word)(handle LevelsKind)word scratch scratch'.
Proof.
 unfold universeListInternModel;destruct(find universeListEq persistent key);[split;apply nodes_extend_refl|].
 destruct on;[destruct(find universeListEq scratch key)|];split;first[apply nodes_extend_refl|apply nodes_extend_push].
Qed.
Theorem universe_list_intern_key key dd on persistent scratch:
 let '(h,persistent',scratch'):=universeListInternModel key dd on persistent scratch in
 find universeListEq persistent' key=Some h \/(on=true /\find universeListEq scratch' key=Some h).
Proof.
 unfold universeListInternModel;destruct(find universeListEq persistent key)eqn:P;[left;exact P|].
 destruct on;[destruct(find universeListEq scratch key)eqn:S|].
 - right;split;[reflexivity|exact S].
 - right;split;[reflexivity|];rewrite(@find_push(list word)(handle LevelsKind)word universeListEq scratch key dd _ key universe_list_eq_law).
   rewrite(proj2(universe_list_eq_law key key)eq_refl);reflexivity.
 - left;rewrite(@find_push(list word)(handle LevelsKind)word universeListEq persistent key dd _ key universe_list_eq_law).
   rewrite(proj2(universe_list_eq_law key key)eq_refl);reflexivity.
Qed.
End AguaLArenaUniverseListInternExtends.
Print Assumptions AguaLArenaUniverseListInternExtends.universe_list_intern_key.
