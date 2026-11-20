(** The actual sort model's scratch-key skip still preserves old rows, and
    its returned key is present in the selected open tier. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaWordAppend AguaLArenaSortInternCode AguaLArenaSortInternOutcome AguaLArenaSortInternModel.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaWordAppend AguaLArenaSortInternCode AguaLArenaSortInternOutcome AguaLArenaSortInternModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSortInternExtends.
Theorem sort_intern_extends kind schema key dd on persistent scratch:
 let '(_,persistent',scratch'):=sortInternModel kind schema key dd on persistent scratch in
 NodesExtend word(handle kind)word persistent persistent' /\ NodesExtend word(handle kind)word scratch scratch'.
Proof.
 unfold sortInternModel;destruct(sortChoice kind on persistent key);[split;apply nodes_extend_refl|].
 destruct on;[destruct(find eqb scratch key)|];split;first[apply nodes_extend_refl|apply nodes_extend_push].
Qed.
Lemma sort_choice_found kind on persistent key h:sortChoice kind on persistent key=Some h->find eqb persistent key=Some h.
Proof. unfold sortChoice;destruct(eqb(if on then sortSkip key else W 0)(W 0));[exact(fun E=>E)|discriminate]. Qed.
Theorem sort_intern_key kind schema key dd on persistent scratch:
 let '(h,persistent',scratch'):=sortInternModel kind schema key dd on persistent scratch in
 find eqb persistent' key=Some h \/(on=true /\ find eqb scratch' key=Some h).
Proof.
 unfold sortInternModel;destruct(sortChoice kind on persistent key)eqn:P;[left;apply sort_choice_found with(on:=on);exact P|].
 destruct on;[destruct(find eqb scratch key)eqn:S|].
 - right;split;[reflexivity|exact S].
 - right;split;[reflexivity|];rewrite(@find_push word(handle kind)word eqb scratch key dd _ key word_eq_law),X64Words.eqb_refl;reflexivity.
 - left;rewrite(@find_push word(handle kind)word eqb persistent key dd _ key word_eq_law),X64Words.eqb_refl;reflexivity.
Qed.
End AguaLArenaSortInternExtends.
Print Assumptions AguaLArenaSortInternExtends.sort_intern_key.
