(** Raw field domains are independent of the base frame below their
    checked parameter/preceding-field slots, for values and denotation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics OpenSyntaxFacts BlockParts BlockPositivity HoleMono CtorReturn
  SpecializedTelescopeDomains SourceFrame SourceTableDomains.
Import ListNotations BlockPositivity.
Unset Implicit Arguments.
Module SourceTableDomainFrame.
Module HM:=HoleMonotonicity.
Module D:=SourceTableDomains.
Module B:=InductiveBlocks.
Fixpoint Bound k fs:Prop:=match fs with []=>True|f::fs=>bvarBound f<=k /\Bound(S k)fs end.
Theorem strip_bound:forall n e fs tail,B.stripPis n e=Some(fs,tail)->forall k,bvarBound e<=k->
  Bound k fs /\bvarBound tail<=k+n.
Proof.
  induction n;intros e fs tail hs k he;cbn[B.stripPis]in hs.
  - inversion hs;subst;split;[exact I|rewrite Nat.add_0_r;exact he].
  - destruct e;try discriminate;destruct(B.stripPis n e2)as[[gs z]|]eqn:ht;try discriminate;inversion hs;subst.
    destruct(IHn e2 gs tail ht(S k)ltac:(cbn[bvarBound]in he;lia))as[hgs htail].
    split;[split;[cbn[bvarBound]in he;lia|exact hgs]|lia].
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem base:forall fs k,Bound k fs->forall ps rho rho',length ps=k->forall xs,
  D.values cval env phi fs(HM.consList ps rho)xs=D.values cval env phi fs(HM.consList ps rho')xs /\
  (D.Denoted cval env phi fs(HM.consList ps rho)xs<->D.Denoted cval env phi fs(HM.consList ps rho')xs).
Proof.
  induction fs as[|f fs ih];intros k hs ps rho rho' hp[|x xs];try solve[split;reflexivity].
  destruct hs as[hb hs];cbn[D.values D.Denoted].
  assert(agree:forall i,i<k->HM.consList ps rho i=HM.consList ps rho' i).
  { intros i hi;apply ConstructorReturnReading.consList_low;rewrite hp;exact hi. }
  pose proof(proj2(SourceFrame.bounded_spec f k)hb)as hbound.
  rewrite(interp_bounded_ext cval env phi f k _ _ hbound agree),
    (WellDenoted_bounded_ext cval env phi f k _ _ hbound agree).
  rewrite <-(SpecializedTelescopeDomains.push_consList V ps x rho),
    <-(SpecializedTelescopeDomains.push_consList V ps x rho').
  destruct(ih(S k)hs(ps++[x])rho rho' ltac:(rewrite length_app,hp;cbn[length];lia)xs)as[he hd].
  rewrite he,hd;split;reflexivity.
Qed.
End Reading.
End SourceTableDomainFrame.
Print Assumptions SourceTableDomainFrame.base.
