(** Singleton proof constructors have unique semantic decoding even
    when their payload is squashed. The union tag identifies member/index;
    the one-constructor bound identifies the branch, and propositional field
    telescopes identify every field value. Source guards must establish the
    explicit singleton/field conditions before enabling Prop-to-Type. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge TupleTower TupleProjection UnionRec
  Syntax Denotes Semantics HoleMono IndexedCtor ConstructorDecoding.
Import ListNotations.
Unset Implicit Arguments.
Module SingletonConstructorDecode.
Section Decode.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(w k:nat)(u:nat->nat)
  (indices:nat->V)(frame:(nat->V)->nat->V)(fields results:nat->list(list Expr)).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Local Abbreviation dec:=(ConstructorDecoding.Dec C M H cval env phi w k u indices frame fields results).
Definition SingletonFields:=forall m,m<k->length(fields m)<=1 /\forall j,j<length(fields m)->
  TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi(frame carrier)(nth j(fields m)[])).
Theorem unique:SingletonFields->forall v e e',dec v e->dec v e'->e=e'.
Proof.
  intros hs v[m[j xs]][m'[j' xs']][hm[i[hi[[hj[hfit hidx]]he]]]][hm'[i'[hi'[[hj'[hfit' hidx']]he']]]].
  cbn[fst snd]in *;rewrite he in he';apply(UnionRecursion.tagged_inj C M H)in he' as[hmm[hii hinj]].
  subst m' i';destruct(hs m hm)as[hlen hprops].
  assert(j=0)by lia;assert(j'=0)by lia;subst j j'.
  pose proof(hprops 0 hj)as hp.
  pose proof(TupleProjection.fits_prop_values C M H _ _ xs hp
    (proj2(TupleTowers.fitsS_fields C M H cval env phi _ _ _)hfit))as hx.
  pose proof(TupleProjection.fits_prop_values C M H _ _ xs' hp
    (proj2(TupleTowers.fitsS_fields C M H cval env phi _ _ _)hfit'))as hx'.
  rewrite hx,hx';reflexivity.
Qed.
End Decode.
End SingletonConstructorDecode.
Print Assumptions SingletonConstructorDecode.unique.
