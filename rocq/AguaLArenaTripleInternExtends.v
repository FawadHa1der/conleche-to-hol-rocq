(** The actual triple model's scratch-key skip still preserves old rows, and
    its returned key is present in the selected open tier. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaPairFind AguaLArenaPairContracts AguaLArenaPairAppendContracts AguaLArenaTripleInternCode AguaLArenaTripleInternOutcome AguaLArenaTripleInternModel AguaLArenaSchemas AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTripleFindLogical AguaLArenaTriplePushCode AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaPairFind AguaLArenaPairContracts AguaLArenaPairAppendContracts AguaLArenaTripleInternCode AguaLArenaTripleInternOutcome AguaLArenaTripleInternModel AguaLArenaSchemas AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTripleFindLogical AguaLArenaTriplePushCode AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTripleInternExtends.
Theorem triple_intern_extends kind key dd on persistent scratch:
 let '(_,persistent',scratch'):=tripleInternModel kind key dd on persistent scratch in
 NodesExtend(word*word*word)(handle ExprKind)word persistent persistent' /\ NodesExtend(word*word*word)(handle ExprKind)word scratch scratch'.
Proof.
 unfold tripleInternModel;destruct(tripleChoice kind on persistent key);[split;apply nodes_extend_refl|].
 destruct on;[destruct(find tripleEq scratch key)|];split;first[apply nodes_extend_refl|apply nodes_extend_push].
Qed.
Lemma triple_choice_found kind on persistent key h:tripleChoice kind on persistent key=Some h->find tripleEq persistent key=Some h.
Proof. unfold tripleChoice;destruct(eqb(if on then tripleSkip kind(fst(fst key))(snd(fst key))(snd key) else W 0)(W 0));[exact(fun E=>E)|discriminate]. Qed.
Theorem triple_intern_key kind key dd on persistent scratch:
 let '(h,persistent',scratch'):=tripleInternModel kind key dd on persistent scratch in
 find tripleEq persistent' key=Some h \/(on=true /\ find tripleEq scratch' key=Some h).
Proof.
 unfold tripleInternModel;destruct(tripleChoice kind on persistent key)eqn:P;[left;apply triple_choice_found with(kind:=kind)(on:=on);exact P|].
 destruct on;[destruct(find tripleEq scratch key)eqn:S|].
 - right;split;[reflexivity|exact S].
 - right;split;[reflexivity|];rewrite(@find_push (word*word*word)(handle ExprKind)word tripleEq scratch key dd _ key triple_eq_law);unfold tripleEq;rewrite !X64Words.eqb_refl;reflexivity.
 - left;rewrite(@find_push (word*word*word)(handle ExprKind)word tripleEq persistent key dd _ key triple_eq_law);unfold tripleEq;rewrite !X64Words.eqb_refl;reflexivity.
Qed.
End AguaLArenaTripleInternExtends.
Print Assumptions AguaLArenaTripleInternExtends.triple_intern_key.
