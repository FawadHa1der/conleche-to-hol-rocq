(** The real lit_hash call supplies the fingerprint to every lookup and
    checked insertion branch of the full natural/string literal interner. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPoolReadback AguaLArenaUniverseListRecord
 AguaLArenaStringReadCode AguaLArenaLitHashFunction AguaLArenaUniverseListRelation AguaLArenaLiteralRawRelation
 AguaLArenaLiteralRawRecord AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralPushCode
 AguaLArenaUniverseListInternCode AguaLArenaLiteralInternTail AguaLArenaLiteralInternOutcome.
Import ListNotations X64Words AguaL AguaLArenaPoolReadback AguaLArenaUniverseListRecord
 AguaLArenaStringReadCode AguaLArenaLitHashFunction AguaLArenaUniverseListRelation AguaLArenaLiteralRawRelation
 AguaLArenaLiteralRawRecord AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralPushCode
 AguaLArenaUniverseListInternCode AguaLArenaLiteralInternTail AguaLArenaLiteralInternOutcome.
Unset Implicit Arguments.
Module AguaLArenaLiteralInternComplete.
Definition literalInternHashState s:=setLoc s 2(universeListHash(poolWords(heap s)(locals s 0)(locals s 1))).
Local Opaque U W universeListHash.
Theorem literal_intern_hash p hashName fuel s r final:lookup p hashName=Some exactLitHash->
 step p(exec p fuel)(universeListInternHash hashName)s=Ok(r,final)->r=Normal /\final=literalInternHashState s.
Proof.
 intro Lookup;cbn[universeListInternHash step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)hashName[locals s 0;locals s 1]s)as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 destruct(lit_hash_invoke p hashName fuel s(locals s 0)(locals s 1)values mid Lookup Call)as[Values State].
 subst values mid;intro Run;injection Run as Signal Output;subst r final;split;[reflexivity|].
 unfold literalInternHashState;rewrite universe_list_hash_slice;reflexivity.
Qed.
Theorem literal_intern_body kind p fuel hashName findName matchName eqName pushName pb sb s on persistent scratch r final:
 LiteralRawStore(heap s)on persistent scratch->lookup p hashName=Some exactLitHash->
 lookup p eqName=Some exactLimbsEq->lookup p matchName=Some(exactLiteralMatch kind eqName)->
 lookup p findName=Some(exactLiteralFind matchName)->lookup p pushName=Some(completeLiteralPush kind)->
 step p(exec p fuel)(universeListInternBody hashName findName pushName pb sb)s=Ok(r,final)->
 exists value,r=Returned[value] /\LiteralInternOutcome pb sb(kind,poolWords(heap s)(locals s 0)(locals s 1))
 (W 0)(heap s)on persistent scratch value(heap final).
Proof.
 intros Store Hash Eq Match Find Push Run;cbn[universeListInternBody step]in Run.
 destruct(step p(exec p fuel)(universeListInternHash hashName)s)as[[sig mid]|err]eqn:H;cbn[bind]in Run;[|discriminate].
 destruct(literal_intern_hash p hashName fuel s sig mid Hash H)as[Signal Output];subst sig mid;cbn[bind]in Run.
 exact(literal_intern_tail kind p fuel findName matchName eqName pushName pb sb(literalInternHashState s)
 on persistent scratch r final eq_refl Store Eq Match Find Push Run).
Qed.
End AguaLArenaLiteralInternComplete.
Print Assumptions AguaLArenaLiteralInternComplete.literal_intern_body.
