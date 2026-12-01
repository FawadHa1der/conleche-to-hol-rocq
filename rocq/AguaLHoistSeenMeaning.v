(** The expression-visited memo denotes actual expression handles. Its
    insert operation records precisely the handle reached by the original walk. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoRelation AguaLFrontTableOverwrite
 AguaLArenaExprMeaningExtension AguaLArenaExprMeaningReadback.
Import ListNotations X64Words AguaL AguaLArenaMemoRelation AguaLFrontTableOverwrite
 AguaLArenaExprMeaningExtension AguaLArenaExprMeaningReadback.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistSeenMeaning.
Definition seenMember key(seen:list word):=existsb(fun old=>X64Words.eqb key old)seen.
Definition SeenMeaning(table:word->option word)seen:=forall key,table key=if seenMember key seen then Some(W 1)else None.
Theorem empty:SeenMeaning(fun _=>None)[].
Proof. intro key;reflexivity. Qed.
Theorem expr_allowed names levels lists graph key value:
 FrontExprMeaning names levels lists graph key value->key<>tombstone.
Proof.
 intro Meaning;pose proof(expr_meaning_fit names levels lists graph key value Meaning)as Bound.
 intro Same;subst key;change(18446744073709551615<4294967296)in Bound;lia.
Qed.
Theorem add table seen key:SeenMeaning table seen->SeenMeaning(bindFront table key(W 1))(key::seen).
Proof. intros Meaning query;unfold bindFront;cbn[seenMember existsb];destruct(X64Words.eqb query key);[reflexivity|apply Meaning]. Qed.
Theorem missing table seen key:SeenMeaning table seen->table key=None->seenMember key seen=false.
Proof. intros Meaning Missing;rewrite(Meaning key)in Missing;destruct(seenMember key seen);[discriminate|reflexivity]. Qed.
Theorem present table seen key value:SeenMeaning table seen->table key=Some value->seenMember key seen=true.
Proof. intros Meaning Present;rewrite(Meaning key)in Present;destruct(seenMember key seen);[reflexivity|discriminate]. Qed.
Theorem member key seen:seenMember key seen=true<->In key seen.
Proof.
 unfold seenMember;rewrite existsb_exists;split.
 - intros[old[Old Equal]];apply X64Words.eqb_spec in Equal;subst old;exact Old.
 - intro Old;exists key;split;[exact Old|apply X64Words.eqb_refl].
Qed.
End AguaLHoistSeenMeaning.
Print Assumptions AguaLHoistSeenMeaning.add.
