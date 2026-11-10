(** Full constructor certificates fit every declared argument domain even
    when the constructor denotes the proof point. Decomposing that actual
    telescope and transporting the checked domain readings recovers the
    retained field fit without a nonpoint-major or injection premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts SpineModel
  HoleMono NormalTelescopeDomains SourceComparisonValues.
Import ListNotations.
Unset Implicit Arguments.
Module CertifiedTelescopeFields.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem split:forall n T ds body,
  B.stripPis n T=Some(ds,body)->forall ps xs rho rest,
  length ps=n->SpineModel.TeleFit cval env phi rho T(ps++xs)rest->
  HM.SpineFit cval env phi rho ds ps /\
  SpineModel.TeleFit cval env phi(HM.consList ps rho)body xs rest.
Proof.
  induction n as[|n ih];intros T ds body hs ps xs rho rest hp hf.
  - destruct ps;[|discriminate];cbn[B.stripPis]in hs;inversion hs;subst.
    exact(conj I hf).
  - destruct T;try discriminate;cbn[B.stripPis]in hs.
    destruct(B.stripPis n T2)as[[more tail]|]eqn:ht;try discriminate.
    inversion hs;subst ds tail;destruct ps as[|p ps];[discriminate|].
    cbn[app]in hf;inversion hf as[|rho' A B a args rest' ha hb];subst.
    destruct(ih T2 more body ht ps xs(push p rho)rest ltac:(inversion hp;reflexivity) hb)as[hds htail].
    split;[split;assumption|exact htail].
Qed.
Theorem fields:forall n T ds body,
  B.stripPis n T=Some(ds,body)->forall xs rho rest,
  length xs=n->SpineModel.TeleFit cval env phi rho T xs rest->
  HM.SpineFit cval env phi rho ds xs /\
  rest=interp cval env phi(HM.consList xs rho)body.
Proof.
  intros n T ds body hs xs rho rest hx hf.
  rewrite <-(app_nil_r xs)in hf.
  destruct(split n T ds body hs xs[]rho rest hx hf)as[hd hr].
  split;[exact hd|exact(SpineModel.fit_nil_inv hr)].
Qed.
Theorem retained:forall n T declared tail normal source target xs rest,
  B.stripPis n T=Some(declared,tail)->
  NormalTelescopeDomains.TypedReads cval env phi source target normal declared->
  length xs=n->SpineModel.TeleFit cval env phi target T xs rest->
  HM.SpineFit cval env phi source normal xs /\
  rest=interp cval env phi(HM.consList xs target)tail.
Proof.
  intros n T declared tail normal source target xs rest hs hr hx hf.
  destruct(fields n T declared tail hs xs target rest hx hf)as[hd he].
  split;[exact(proj2(NormalTelescopeDomains.fit_transfer cval env phi normal declared source target hr xs)hd)|exact he].
Qed.
(** Source comparisons are weak only at proof values. A common checked
    domain identifies those proof values, so the entire fitted argument
    list agrees even when every result is the proof point. *)
Theorem arguments:forall xs ys,Forall2 SourceComparisonValues.WeakEq xs ys->
  forall T rho left right,WellDenoted cval env phi rho T->
  SpineModel.TeleFit cval env phi rho T xs left->
  SpineModel.TeleFit cval env phi rho T ys right->xs=ys.
Proof.
  intros xs ys he;induction he as[|a b xs ys hab hrest ih];intros T rho left right hw hl hr;[reflexivity|].
  inversion hl as[|rho' A B a' xs' left' ha hxs];subst.
  inversion hr as[|rho' A' B' b' ys' right' hb hys];subst.
  cbn[WellDenoted]in hw;destruct hw as[hwA[hA[hwB hB]]].
  assert(hsame:a=b)by(exact(IsTy_eq_of_ne_pt hA ha hb hab));subst b.
  f_equal;exact(ih B(push a rho)left right(hwB a ha)hxs hys).
Qed.
End Reading.
End CertifiedTelescopeFields.
Print Assumptions CertifiedTelescopeFields.retained.
