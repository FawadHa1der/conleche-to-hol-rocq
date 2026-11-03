(** A checked constructor accepts exactly its former's parameter values.
    This uses the actual Unsupported parameter-comparison branch of
    checkSumCtor and the typed source comparison service. No equality of
    raw binder syntax, or injectivity of semantic Pi sets, is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping
  FlatPosMono HoleMono ParameterContextBridge ParameterComparison SpecializedTelescopeDomains
  SourceClaims SourceConstants SourceDeclaration SourceFrame.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorParameterFit.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono SourceFrame.
Theorem checked_parameters:forall ops env0 env t lps np ni resSort isProp large cv nf cvTa out sorts,
  checkSumCtor ops env0 env t lps np ni resSort isProp large cv nf cvTa=ret(out,sorts)->
  checkConstantVal ops env cv=ret tt /\ exists ps body qs rest,
    openPisAtFvars np(cv_type cvTa)0=Some(ps,body) /\
    openPisAtFvars np(cv_type cv)0=Some(qs,rest) /\
    checkStructDomsAt ops env 0 qs(map fvarTypeD ps)np=ret tt.
Proof.
  intros ops env0 env t lps np ni resSort isProp large cv nf cvTa out sorts hc;unfold checkSumCtor in hc.
  apply bind_ok in hc as[[] [ht hc]];split;[exact ht|].
  apply bind_ok in hc as[cb[hcb hc]];apply bind_ok in hc as[[] [hret hc]].
  apply bind_ok in hc as[[qs rest][hq hc]];apply unwrap_ok in hq.
  apply bind_ok in hc as[[ps body][hp hc]];apply unwrap_ok in hp.
  apply bind_ok in hc as[[] [hdom hc]].
  exists ps,body,qs,rest;repeat split;assumption.
Qed.
Section Parameters.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(m:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Let cv:=em_cval m.
Hypothesis defeq_calls:forall d a b,opDefEq ops env d a b=ret true->SourceClaims.DefEq env m phi d a b.
Theorem comparison_fit:forall np a b ps body qs rest as_ atail bs btail kind,
  openPisAtFvars np a 0=Some(ps,body)->openPisAtFvars np b 0=Some(qs,rest)->
  checkDomsAt ops env kind 0 qs(map fvarTypeD ps)np=ret tt->
  hasFvar a=false->bvarBound a=0->hasFvar b=false->bvarBound b=0->
  (forall rho,WellDenoted cv env phi rho a /\ IsTy(interp cv env phi rho a))->
  (forall rho,WellDenoted cv env phi rho b /\ IsTy(interp cv env phi rho b))->
  InductiveBlocks.stripPis np a=Some(as_,atail)->InductiveBlocks.stripPis np b=Some(bs,btail)->forall rho xs,
  (HoleMonotonicity.SpineFit cv env phi rho bs xs<->HoleMonotonicity.SpineFit cv env phi rho as_ xs).
Proof.
  intros np a b ps body qs rest as_ atail bs btail kind hp hq hc hca hba hcb hbb hta htb ha hb rho xs.
  assert(hsa:Scoped 0 a)by(split;[apply wscoped_range;apply SourceConstants.closed_scoped;exact hca|exact hba]).
  assert(hsb:Scoped 0 b)by(split;[apply wscoped_range;apply SourceConstants.closed_scoped;exact hcb|exact hbb]).
  pose proof(SpecializedTelescopeDomains.opened_domains _ _ _ _ _ hp hsa _ _ ha)as hpa.
  pose proof(SpecializedTelescopeDomains.opened_domains _ _ _ _ _ hq hsb _ _ hb)as hqb.
  rewrite SpecializedTelescopeDomains.closeFields_no_free in hpa by(apply(SpecializedTelescopeDomains.strip_scoped _ _ _ _ ha);destruct hsa;lia).
  rewrite SpecializedTelescopeDomains.closeFields_no_free in hqb by(apply(SpecializedTelescopeDomains.strip_scoped _ _ _ _ hb);destruct hsb;lia).
  rewrite <-hpa,<-hqb;refine(ParameterComparison.opened_fit env m phi ops defeq_calls np _ _ _ _ _ _ _ hp hq _ [] _ _ rho I xs).
  - intros j x y hj hx hy;apply(ParameterComparison.checked_rows ops env kind 0 qs(map fvarTypeD ps)np hc j x(fvarTypeD y)hj hx).
    rewrite nth_error_map,hy;reflexivity.
  - exact(ParameterComparison.closed_framed env m phi a hca hba hta).
  - exact(ParameterComparison.closed_framed env m phi b hcb hbb htb).
Qed.
Hypothesis checked_types:forall c,checkConstantVal ops env c=ret tt->forall rho,
  WellDenoted cv env phi rho(cv_type c) /\ IsTy(interp cv env phi rho(cv_type c)).
Theorem constructor_fit:forall env0 t lps np ni resSort isProp large ctor nf former out sorts pds body cds leaf,
  checkSumCtor ops env0 env t lps np ni resSort isProp large ctor nf former=ret(out,sorts)->
  hasFvar(cv_type former)=false->bvarBound(cv_type former)=0->
  (forall rho,WellDenoted cv env phi rho(cv_type former) /\ IsTy(interp cv env phi rho(cv_type former)))->
  InductiveBlocks.stripPis np(cv_type former)=Some(pds,body)->
  InductiveBlocks.stripPis np(cv_type ctor)=Some(cds,leaf)->forall rho xs,
  (HoleMonotonicity.SpineFit cv env phi rho cds xs<->HoleMonotonicity.SpineFit cv env phi rho pds xs).
Proof.
  intros env0 t lps np ni resSort isProp large ctor nf former out sorts pds body cds leaf
    hc hf hb ht hp hctor rho xs.
  destruct(checked_parameters ops env0 env t lps np ni resSort isProp large ctor nf former out sorts hc)
    as[hty[ps[opened[qs[tail[ho[hq hdom]]]]]]].
  destruct(SourceDeclaration.checked_scope ops env ctor hty)as[hl[hfree hbound]].
  exact(comparison_fit np(cv_type former)(cv_type ctor)ps opened qs tail pds body cds leaf Unsupported ho hq hdom
    hf hb hfree hbound ht(checked_types ctor hty)hp hctor rho xs).
Qed.
End Parameters.
End ConstructorParameterFit.
Print Assumptions ConstructorParameterFit.constructor_fit.
