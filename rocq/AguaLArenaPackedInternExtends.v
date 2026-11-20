(** The actual packed-pair model's scratch-key skip still preserves old rows, and
    its returned key is present in the selected open tier. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaPairFind AguaLArenaPairContracts AguaLArenaPairAppendContracts AguaLArenaPackedInternCode AguaLArenaPackedInternOutcome AguaLArenaPackedInternModel.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaPairFind AguaLArenaPairContracts AguaLArenaPairAppendContracts AguaLArenaPackedInternCode AguaLArenaPackedInternOutcome AguaLArenaPackedInternModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedInternExtends.
Theorem packed_intern_extends D kind schema key dd on persistent scratch:
 let '(_,persistent',scratch'):=packedInternModel D kind schema key dd on persistent scratch in
 NodesExtend(word*word)(handle kind)D persistent persistent' /\ NodesExtend(word*word)(handle kind)D scratch scratch'.
Proof.
 unfold packedInternModel;destruct(packedChoice D kind on persistent key);[split;apply nodes_extend_refl|].
 destruct on;[destruct(find pairEq scratch key)|];split;first[apply nodes_extend_refl|apply nodes_extend_push].
Qed.
Lemma packed_choice_found D kind on persistent key h:packedChoice D kind on persistent key=Some h->find pairEq persistent key=Some h.
Proof. unfold packedChoice;destruct(eqb(if on then packedSkip(fst key)(snd key) else W 0)(W 0));[exact(fun E=>E)|discriminate]. Qed.
Theorem packed_intern_key D kind schema key dd on persistent scratch:
 let '(h,persistent',scratch'):=packedInternModel D kind schema key dd on persistent scratch in
 find pairEq persistent' key=Some h \/(on=true /\ find pairEq scratch' key=Some h).
Proof.
 unfold packedInternModel;destruct(packedChoice D kind on persistent key)eqn:P;[left;apply packed_choice_found with(on:=on);exact P|].
 destruct on;[destruct(find pairEq scratch key)eqn:S|].
 - right;split;[reflexivity|exact S].
 - right;split;[reflexivity|];rewrite(@find_push (word*word)(handle kind)D pairEq scratch key dd _ key pair_eq_law);unfold pairEq;rewrite !X64Words.eqb_refl;reflexivity.
 - left;rewrite(@find_push (word*word)(handle kind)D pairEq persistent key dd _ key pair_eq_law);unfold pairEq;rewrite !X64Words.eqb_refl;reflexivity.
Qed.
End AguaLArenaPackedInternExtends.
Print Assumptions AguaLArenaPackedInternExtends.packed_intern_key.
