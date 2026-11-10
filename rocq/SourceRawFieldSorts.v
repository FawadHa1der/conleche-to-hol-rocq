(** The universes returned by actual constructor checking grade its
    original raw field domains along any fitting parameter/payload vector. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc
  CtorReturn CtorCheckFacts SourceFrame SourceConstants SourceDeclaration SourceClaims ParameterComparison
  SpecializedTelescopeDomains SpecializedTelescopeReading ConstructorFieldDomains NormalTelescopeDomains
  OpenTelescopeContext SingletonDomainTransport SourceFieldSortChecks.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRawFieldSorts.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps).
Local Abbreviation cval:=(em_cval model).
Hypothesis infer:forall phi d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall phi d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Theorem checked:forall env0 name lps np ni resSort prop large cv nf former out sorts,
  checkSumCtor ops env0 env name lps np ni resSort prop large cv nf former=ret(out,sorts)->
  forall pds pbody fs leaf,B.stripPis np(cv_type cv)=Some(pds,pbody)->B.stripPis nf pbody=Some(fs,leaf)->
  forall phi base ps xs,HM.SpineFit cval env phi base pds ps->HM.SpineFit cval env phi(HM.consList ps base)fs xs->
  forall i,i<nf->interp cval env phi(HM.consList(firstn i xs)(HM.consList ps base))(nth i fs(ESort LZero))
    ∈ˢ typeU(Level_eval phi(nth i sorts LZero)).
Proof.
  intros env0 name lps np ni resSort prop large cv nf former out sorts hc pds pbody fs leaf hp hf phi base ps xs hpfit hfit i hi.
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc)as[he[hchecked hex]].
  destruct hex as[ds[z[pfvs[body[qs[tail[vs[rest[hs[hh[har[hprefix hmore]]]]]]]]]]]].
  destruct hmore as[hps[hqs[hcmp[hvs[hret[hresolve[hiresolve hfields]]]]]]].
  destruct(SourceDeclaration.checked_scope _ _ _ hchecked)as[hlps[hno hbound']].
  assert(hfree:fvarRange(cv_type cv)=0).
  { pose proof(SourceFrame.wscoped_range _ 0(SourceConstants.closed_scoped _ 0 hno));lia. }
  assert(hbound:bvarBound(cv_type cv)=0)by exact hbound'.
  assert(hsrc:Scoped 0(cv_type cv))by(split;lia).
  pose proof(SpecializedTelescopeDomains.opened_domains _ _ _ _ _ hps hsrc pds pbody hp)as hdomains.
  rewrite SpecializedTelescopeDomains.closeFields_no_free in hdomains
    by(apply(SpecializedTelescopeDomains.strip_scoped _ _ _ _ hp);destruct hsrc;lia).
  assert(hpfit':HM.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0(map fvarTypeD pfvs))ps)
    by(rewrite hdomains;exact hpfit).
  pose proof(ParameterComparison.closed_framed env model phi(cv_type cv)hno hbound
    (SourceDeclaration.closed_type_sound env model ops(fun ph=>infer ph 0)(fun ph=>sort ph 0)cv hchecked phi))as hframed.
  destruct(OpenTelescopeContext.residual cval env phi _ _ _ _ _ hps [] base hframed I ps hpfit')as[gamma[hframe hsat]].
  cbn[Nat.add]in hframe.
  destruct(openPisAtFvars_vars _ _ _ _ _ hps)as[hplen hpvars].
  assert(hpslen:length ps=np).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hpfit)as hn.
    rewrite(proj1(B.stripPis_rebuild _ _ _ _ hp))in hn;exact hn. }
  assert(hpscope:forall a,In a pfvs->Scoped np a).
  { intros a ha;apply In_nth_error in ha as[j hj];destruct(hpvars j a hj)as[t ht];subst a;unfold Scoped;cbn[fvarRange bvarBound Nat.add].
    assert(j<length pfvs)by(apply nth_error_Some;rewrite hj;discriminate);split;lia. }
  pose proof(SpecializedTelescopeReading.closed_specialized_read cval env phi pfvs(cv_type cv)body pds pbody nf fs leaf np vs rest
    hpscope hfree hbound ltac:(rewrite hplen;exact hp)hf(OpenTelescopeContext.substitution _ _ _ _ _ hps)hvs(HM.consList ps base)base)as hread.
  rewrite(OpenTelescopeContext.values cval env phi _ _ _ _ _ hps ps base hpslen)in hread.
  pose proof(ConstructorFieldDomains.strong_typed cval env phi _ _ _ _ hread)as htyped.
  pose proof(NormalTelescopeDomains.fit_transfer cval env phi fs _ _ _ htyped xs)as htransfer.
  pose proof(SourceFieldSortChecks.opened env model phi ops(infer phi)(sort phi)nf body np vs rest gamma _
    (skipn np(getAppArgs rest))resSort sorts prop large hvs hframe hsat hfields xs(proj1 htransfer hfit)i hi)as hsort.
  exact(eq_ind _ (fun A:V=>A ∈ˢ typeU(Level_eval phi(nth i sorts LZero)))hsort _
    (SingletonDomainTransport.field_read C M H cval env phi fs _ _ _ htyped xs hfit i
      ltac:(rewrite(proj1(B.stripPis_rebuild _ _ _ _ hf));exact hi))).
Qed.
End Reading.
End SourceRawFieldSorts.
Print Assumptions SourceRawFieldSorts.checked.
