(** Full constructor certificates and the accepted parameter comparison
    identify constructor parameters with recursor parameters, including
    proof-valued arguments. Equality is recovered in their common checked
    dependent telescope, rather than from injectivity of an applied type. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenSyntaxFacts HoleMono SpineModel SourceClaims SourceComparisonValues CertifiedTelescopeFields ConstructorParameterFit.
Import ListNotations.
Unset Implicit Arguments.
Module FittedParameterEquality.
Import BlockInstallation BlockPositivity OpenSyntaxFacts.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Section Equality.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma fit_telescope:forall n T ds body,B.stripPis n T=Some(ds,body)->forall rho xs,
  HM.SpineFit cval env phi rho ds xs->
  SpineModel.TeleFit cval env phi rho T xs(interp cval env phi(HM.consList xs rho)body).
Proof.
  induction n as[|n ih];intros T ds body hs rho xs hf.
  - cbn[B.stripPis]in hs;inversion hs;subst ds body;destruct xs;[constructor|contradiction].
  - destruct T;try discriminate;cbn[B.stripPis]in hs.
    destruct(B.stripPis n T2)as[[more tail]|]eqn:ht;try discriminate;inversion hs;subst ds tail.
    destruct xs as[|x xs];[contradiction|];destruct hf as[hx hxs];constructor;[exact hx|exact(ih T2 more body ht(push x rho)xs hxs)].
Qed.
Theorem arguments:forall np T pds body rho ps qs,
  B.stripPis np T=Some(pds,body)->WellDenoted cval env phi rho T->
  HM.SpineFit cval env phi rho pds ps->HM.SpineFit cval env phi rho pds qs->
  Forall2 SourceComparisonValues.WeakEq ps qs->ps=qs.
Proof.
  intros np T pds body rho ps qs hs hw hp hq he.
  exact(CertifiedTelescopeFields.arguments cval env phi ps qs he T rho _ _ hw
    (fit_telescope np T pds body hs rho ps hp)(fit_telescope np T pds body hs rho qs hq)).
Qed.
End Equality.
Section Checked.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cval:=(em_cval model).
Hypothesis equal_calls:forall d a b,opDefEq ops env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis checked_types:forall c,checkConstantVal ops env c=ret tt->forall rho,
  WellDenoted cval env phi rho(cv_type c) /\IsTy(interp cval env phi rho(cv_type c)).
Theorem checked_constructor:forall env0 name lps np ni sort prop large ctor nf former out sorts pds body cds leaf,
  checkSumCtor ops env0 env name lps np ni sort prop large ctor nf former=ret(out,sorts)->
  hasFvar(cv_type former)=false->bvarBound(cv_type former)=0->
  (forall rho,WellDenoted cval env phi rho(cv_type former) /\IsTy(interp cval env phi rho(cv_type former)))->
  B.stripPis np(cv_type former)=Some(pds,body)->B.stripPis np(cv_type ctor)=Some(cds,leaf)->
  forall rho ps qs xs rest,length ps=np->
  SpineModel.TeleFit cval env phi rho(cv_type ctor)(ps++xs)rest->
  HM.SpineFit cval env phi rho pds qs->Forall2 SourceComparisonValues.WeakEq ps qs->
  ps=qs /\SpineModel.TeleFit cval env phi(HM.consList qs rho)leaf xs rest.
Proof.
  intros env0 name lps np ni sort prop large ctor nf former out sorts pds body cds leaf
    hr hfree hbound htyped hp hc rho ps qs xs rest hlen hfit hqs he.
  destruct(CertifiedTelescopeFields.split cval env phi np(cv_type ctor)cds leaf hc ps xs rho rest hlen hfit)as[hps htail].
  pose proof(proj1(ConstructorParameterFit.constructor_fit env model phi ops equal_calls checked_types
    env0 name lps np ni sort prop large ctor nf former out sorts pds body cds leaf
    hr hfree hbound htyped hp hc rho ps)hps)as hformer.
  assert(hsame:ps=qs)by(exact(arguments cval env phi np(cv_type former)pds body rho ps qs hp(proj1(htyped rho))hformer hqs he)).
  split;[exact hsame|rewrite <-hsame;exact htail].
Qed.
End Checked.
End FittedParameterEquality.
Print Assumptions FittedParameterEquality.arguments.
Print Assumptions FittedParameterEquality.checked_constructor.
