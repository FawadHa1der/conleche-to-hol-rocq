(** Every branch of the finite exact word-intern model preserves all old
    rows and keeps its returned key bound in the selected open tier. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaWordAppend AguaLArenaWordInternModel.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension AguaLArenaWordAppend AguaLArenaWordInternModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordInternExtends.
Theorem word_intern_extends D kind schema key dd on persistent scratch:
 let '(_,persistent',scratch'):=wordInternModel D kind schema key dd on persistent scratch in
 NodesExtend word(handle kind)D persistent persistent' /\ NodesExtend word(handle kind)D scratch scratch'.
Proof.
 unfold wordInternModel;destruct(find eqb persistent key);[split;apply nodes_extend_refl|].
 destruct on;[destruct(find eqb scratch key)|];split;first[apply nodes_extend_refl|apply nodes_extend_push].
Qed.
Theorem word_intern_key D kind schema key dd on persistent scratch:
 let '(h,persistent',scratch'):=wordInternModel D kind schema key dd on persistent scratch in
 find eqb persistent' key=Some h \/(on=true /\ find eqb scratch' key=Some h).
Proof.
 unfold wordInternModel;destruct(find eqb persistent key)eqn:P;[left;exact P|].
 destruct on;[destruct(find eqb scratch key)eqn:S|].
 - right;split;[reflexivity|exact S].
 - right;split;[reflexivity|];rewrite(@find_push word(handle kind)D eqb scratch key dd _ key word_eq_law),X64Words.eqb_refl;reflexivity.
 - left;rewrite(@find_push word(handle kind)D eqb persistent key dd _ key word_eq_law),X64Words.eqb_refl;reflexivity.
Qed.
End AguaLArenaWordInternExtends.
Print Assumptions AguaLArenaWordInternExtends.word_intern_key.
