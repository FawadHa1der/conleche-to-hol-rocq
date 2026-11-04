(** The indexed singleton decoder covers the source's full field guard:
    each field is either a proof or recoverable from the result indices.
    Index-telescope typing is retained explicitly, including the Prop-index
    case where tuple projection requires propositional index domains. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge TupleTower TupleProjection UnionRec
  Syntax Denotes Semantics HoleMono IndexedCtor ConstructorDecoding IndexedSingletonFields.
Import ListNotations.
Unset Implicit Arguments.
Module IndexedSingletonDecode.
Section Decode.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(w k:nat)(u:nat->nat)
  (indices:nat->V)(frame:(nat->V)->nat->V)(fields results:nat->list(list Expr))
  (indexArity:nat->nat)(indexTele:forall m,@TupleTowers.TeleS V(indexArity m)).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Local Abbreviation dec:=(ConstructorDecoding.Dec C M H cval env phi w k u indices frame fields results).
Definition Conditions:=forall m,m<k->length(fields m)<=1 /\
  (u m=0->TupleTowers.PropS C M(indexTele m)) /\forall j,j<length(fields m)->
  IndexedSingletonFields.Determines C M H cval env phi(frame carrier)(nth j(fields m)[])(nth j(results m)[]) /\
  forall xs,HoleMonotonicity.SpineFit cval env phi(frame carrier)(nth j(fields m)[])xs->
    TupleTowers.FitsS C(indexTele m)
      (map(interp cval env phi(HoleMonotonicity.consList xs(frame carrier)))(nth j(results m)[])).
Theorem unique:Conditions->forall v e e',dec v e->dec v e'->e=e'.
Proof.
  intros hs v[m[j xs]][m'[j' xs']][hm[i[hi[[hj[hfit hidx]]he]]]][hm'[i'[hi'[[hj'[hfit' hidx']]he']]]].
  cbn[fst snd]in *;rewrite he in he';apply(UnionRecursion.tagged_inj C M H)in he' as[hmm[hii hinj]].
  subst m';destruct(hs m hm)as[hlen[hprop hfields]].
  assert(j=0)by lia;assert(j'=0)by lia;subst j j';destruct(hfields 0 hj)as[hd ht].
  assert(hindexes:map(interp cval env phi(HoleMonotonicity.consList xs(frame carrier)))(nth 0(results m)[])=
    map(interp cval env phi(HoleMonotonicity.consList xs'(frame carrier)))(nth 0(results m)[])).
  { apply(TupleProjection.tupW_inj C M H(u m)(indexArity m)(indexTele m));
      [exact hprop|exact(ht xs hfit)|exact(ht xs' hfit')|].
    exact(eq_trans hidx(eq_trans hii(eq_sym hidx'))). }
  pose proof(IndexedSingletonFields.unique C M H cval env phi _ _ _ hd xs xs' hfit hfit' hindexes)as heq;
    subst xs';reflexivity.
Qed.
End Decode.
End IndexedSingletonDecode.
Print Assumptions IndexedSingletonDecode.unique.
