(** Full list records retain their physical sequence and FNV fingerprint.
    Equality compares all words and is independent of pool allocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaTable
 AguaLArenaPoolHash AguaLArenaPoolReadback AguaLArenaPoolHashReadback AguaLArenaPoolEquality AguaLArenaPoolEqualityBytes
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListMatch.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaTable
 AguaLArenaPoolHash AguaLArenaPoolReadback AguaLArenaPoolHashReadback AguaLArenaPoolEquality AguaLArenaPoolEqualityBytes
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListMatch.
Unset Implicit Arguments.
Module AguaLArenaUniverseListRecord.
Fixpoint universeListEq(a b:list word):bool:=match a,b with
|[],[]=>true|x::xs,y::ys=>X64Words.eqb x y &&universeListEq xs ys|_,_=>false end.
Theorem universe_list_eq_law:EqbLaw universeListEq.
Proof.
 intros a;induction a as[|x xs IH];intros[|y ys];cbn[universeListEq];try(split;intro E;discriminate);[tauto|].
 rewrite andb_true_iff,X64Words.eqb_spec,IH;split;[intros[A B];subst;reflexivity|intro E;injection E;auto].
Qed.
Definition universeListHash xs:=fold_left poolHashStep xs fnvSeed.
Theorem universe_list_hash_slice m o l:universeListHash(poolWords m o l)=poolHash m o l.
Proof. symmetry;apply pool_hash_words. Qed.
Theorem pool_words_length m o l:List.length(poolWords m o l)=Z.to_nat(U l).
Proof. unfold poolWords;generalize(W 0);induction(Z.to_nat(U l));intro i;cbn[poolWordsFrom List.length];[reflexivity|rewrite IHn;reflexivity]. Qed.
Theorem pool_eq_words m a b l:poolEq m a b l(W 0)=true<->poolWords m a l=poolWords m b l.
Proof.
 rewrite pool_eq_bytes,!name_pool_bytes_words;split;[apply nat_words_injective|intro E;rewrite E;reflexivity].
Qed.
Definition UniverseListConsRecord m t i key:=universeListRecord m t i=key /\
 field(constructorSchema CLevels)m t i(W 2)=universeListHash key.
Local Opaque U W.
Theorem universe_list_record_match m t i o l key:UniverseListConsRecord m t i key->
 (universeListMatchValue m t i o l(universeListHash(poolWords m o l))=true<->key=poolWords m o l).
Proof.
 intros[Words Hash];unfold universeListRecord in Words.
 unfold universeListMatchValue;rewrite !andb_true_iff,!X64Words.eqb_spec;split.
 - intros[[H L]Equal];apply pool_eq_words in Equal;rewrite L in Words;rewrite Words in Equal;exact Equal.
 - intro Key;rewrite Key in Words,Hash.
   assert(Length:field(constructorSchema CLevels)m t i(W 1)=l).
   { apply U_injective;pose proof(f_equal(@List.length word)Words)as Size;rewrite !pool_words_length in Size.
     pose proof(U_range(field(constructorSchema CLevels)m t i(W 1)));pose proof(U_range l);lia. }
   split;[split;assumption|];apply pool_eq_words;rewrite Length in Words;exact Words.
Qed.
End AguaLArenaUniverseListRecord.
Print Assumptions AguaLArenaUniverseListRecord.universe_list_record_match.
