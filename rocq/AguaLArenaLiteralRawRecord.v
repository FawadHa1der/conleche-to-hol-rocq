(** The shared CLit key retains its physical discriminator and complete
    word sequence. Both natural and string records participate in one table;
    equality is exact and never relies on an injective fingerprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPoolReadback AguaLArenaPoolEquality AguaLArenaUniverseListRecord AguaLArenaLiteralMatch.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPoolReadback AguaLArenaPoolEquality AguaLArenaUniverseListRecord AguaLArenaLiteralMatch.
Unset Implicit Arguments.
Module AguaLArenaLiteralRawRecord.
Definition literalRawKey:Type:=(word*list word)%type.
Definition literalRawEq(a b:literalRawKey):bool:=eqb(fst a)(fst b)&&universeListEq(snd a)(snd b).
Theorem literal_raw_eq_law:EqbLaw literalRawEq.
Proof.
 intros[k xs][k' ys];unfold literalRawEq;cbn[fst snd];rewrite andb_true_iff,eqb_spec,(universe_list_eq_law xs ys).
 split;[intros[-> ->];reflexivity|intro E;injection E;auto].
Qed.
Definition literalRawHash(key:literalRawKey):=universeListHash(snd key).
Definition LiteralRawRecord m t i(key:literalRawKey):=
 field(constructorSchema CLit)m t i(W 0)=fst key /\
 poolWords m(field(constructorSchema CLit)m t i(W 1))(field(constructorSchema CLit)m t i(W 2))=snd key /\
 field(constructorSchema CLit)m t i(W 3)=literalRawHash key.
Local Opaque U W.
Theorem literal_raw_record_match kind m t i offset length key:
 LiteralRawRecord m t i key->
 (literalMatchValue kind m t i offset length(literalRawHash(kind,poolWords m offset length))=true<->key=(kind,poolWords m offset length)).
Proof.
 destruct key as[k xs];intros[Kind[Words Hash]];unfold literalMatchValue;rewrite !andb_true_iff,!eqb_spec.
 cbn[fst snd]in Kind,Words;split.
 - intros[[[K H]Length]Equal];apply pool_eq_words in Equal;rewrite Length in Words.
   rewrite Kind in K;rewrite Equal in Words;rewrite <-Words,K;reflexivity.
 - intro Key;injection Key as K XS;rewrite K in Kind,Hash;rewrite XS in Words,Hash.
   assert(Length:field(constructorSchema CLit)m t i(W 2)=length).
   { apply U_injective;pose proof(f_equal(@List.length word)Words)as Count;rewrite !pool_words_length in Count.
     pose proof(U_range(field(constructorSchema CLit)m t i(W 2)));pose proof(U_range length);lia. }
   split;[split;[split;[exact Kind|exact Hash]|exact Length]|apply pool_eq_words;rewrite Length in Words;exact Words].
Qed.
End AguaLArenaLiteralRawRecord.
Print Assumptions AguaLArenaLiteralRawRecord.literal_raw_record_match.
