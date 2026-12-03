(** Source-only draft: the exact two projections needed between a new
    constant record and its value group. This is a proved effect relation,
    not a caller-supplied invariant for the installation theorem. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLBceFacts.
Import X64Words AguaL AguaLArenaMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecPreserved.
Record ErecPreserved before after:Prop:={
 erec_words:words after(tier0 136)=words before(tier0 136);
 erec_top:readWord after(tier0 1)(W 129)=readWord before(tier0 1)(W 129)
}.
Lemma refl m:ErecPreserved m m.
Proof. constructor;reflexivity. Qed.
Lemma trans first middle last:ErecPreserved first middle->ErecPreserved middle last->ErecPreserved first last.
Proof. intros[A B][C D];constructor;[rewrite C,A|rewrite D,B];reflexivity. Qed.
Lemma word m array index value:
 array<>tier0 136->(array<>tier0 1\/index<>W 129)->ErecPreserved m(set64 m array index value).
Proof.
 intros Other Cell;constructor.
 - cbn[set64 words];destruct(tierEq(tier0 136)array)eqn:Same.
   + apply AguaLBceFacts.tierEq_eq in Same;congruence.
   + reflexivity.
 - destruct Cell as[Control|Index].
   + apply read_word_set64_other;congruence.
   + destruct(tierEq(tier0 1)array)eqn:Same.
     * apply AguaLBceFacts.tierEq_eq in Same;subst array;apply read_word_set64_index;congruence.
     * apply read_word_set64_other;intro Equal;subst array;cbn[tierEq tier0 arr hi]in Same;discriminate.
Qed.
Lemma half m array index value:
 array<>tier0 136->array<>tier0 1->ErecPreserved m(set32 m array index value).
Proof. intros Record Control;unfold set32;apply word;[exact Record|left;exact Control]. Qed.
Lemma byte m array index value:ErecPreserved m(set8 m array index value).
Proof. constructor;reflexivity. Qed.
Lemma global m name value:ErecPreserved m(setGlobal m name value).
Proof. constructor;reflexivity. Qed.
Lemma reads before after:ErecPreserved before after->forall query,
 readWord after(tier0 136)query=readWord before(tier0 136)query.
Proof. intros[Words Top]query;unfold readWord;rewrite Words;reflexivity. Qed.
Lemma owned before after pointer:ErecPreserved before after->
 U pointer+8<=U(readWord before(tier0 1)(W 129))->
 U pointer+8<=U(readWord after(tier0 1)(W 129)).
Proof. intros[Words Top]Bound;rewrite Top;exact Bound. Qed.
End AguaLErecPreserved.
Print Assumptions AguaLErecPreserved.owned.
