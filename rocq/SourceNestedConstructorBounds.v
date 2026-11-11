(** An actual reached constructor's telescope induction yields a finite
    source support bound. Stored signatures construct both candidate
    contexts, and every domain's payload-universe grading is transported
    from its recorded constructor reading. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity OpenTyping HoleMono HoleAcc FlatPosAcc FlatTeleAcc FieldWalkFacts
  SourceFrame SourceClaims SourceFramedReading SourceVariableBindings SourceOpenBindings ParameterContextBridge
  NestedPosDeriv NestedMonoMotive NestedTelescopeAcc NestedFiniteSupport TelescopeMaskedBounds
  NestedComparableRelation NestedAccessibilityRelation NestedHolePositions NestedSubstitutionReading
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  StoredContainerGroup StoredGroupValues StoredGroupRelation StoredGroupComparable StoredNestedBindings StoredNestedContext
  SourceNestedGroupContext SourceStoredNestedCrest SourceStoredNestedBounds.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedConstructorBounds.
Import BlockInstallation BlockPositivity OpenTyping.
Section Bounds.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:StoredConstructorReading.Holds C M H datum env.
Hypothesis metadata:StoredContainerCoverage.BlockOk env ctx datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Variables(vars:list Expr)(prog:list NestHole)(us:list Level)(ds:list Expr)(grp:list(Name*Expr))(lps:list Name).
Hypothesis depth:length vars=hiAt ctx(length prog).
Hypothesis group:StoredContainerGroup.Facts ctx datum(length vars)us ds grp.
Hypothesis bound:SourceOpenBindings.Bound vars.
Hypothesis frames:Forall(SourceFrame.Frame(length vars))ds.
Hypothesis known:Forall(SourceVariableBindings.Known vars)ds.
Local Abbreviation psi:=(UniverseCompare.substFn phi lps us).
Local Abbreviation w:=(StoredLfpDatum.level datum psi).
Local Abbreviation parameters:=(fun rho=>HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(length vars)rho ds)rho).
Hypothesis counts:length ds=length(StoredLfpDatum.params datum psi).
Hypothesis checked:forall rho,Sat cval env phi(SourceVariableBindings.ContextOf vars)rho->
  StoredLfpDatum.ParameterSat C M H datum psi(parameters rho)/\
  Forall(fun a=>WellDenoted cval env phi rho(readAt(length vars)a))ds.
Variable r:@HoleMonotonicity.FrameRel V.
Hypothesis inherited:FlatPositivityAcc.AccHoleFrame ctx prog(length vars)(NestedHolePositions.Q ctx prog(length vars))r.
Hypothesis satisfied:NestedMonoMotive.Satisfied env model phi vars r.
Hypothesis free:w<>0->HoleAccessibility.PtFreeOn C M H(NestedHolePositions.Q ctx prog(length vars))r.
Hypothesis symmetric:NestedComparableRelation.Symmetric r.
Hypothesis left:NestedComparableRelation.LeftReflexive r.
Local Abbreviation relation:=(StoredGroupRelation.Rel C M H datum grp psi parameters r).
Local Abbreviation next:=(rev(NestedPositivity.grpNews us ds(length vars)grp)++prog).
Local Abbreviation q:=(NestedHolePositions.Q ctx next(length vars+length grp)).
Theorem constructor:forall c j cv nf crest ty u kinds fields res trees,
  c<StoredLfpDatum.width datum->j<StoredLfpDatum.constructorCount datum c->
  StoredConstructorReading.Entry C M H datum env c j cv(length ds)nf->cv_lparams cv=lps->
  NoDup lps->length us=length lps->
  nestCrest(map fst grp)us ds(NestedPositivity.grpHoles(length vars)grp)(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
  opInfer ops env(length vars+length grp)crest=ret ty->opEnsureSort ops env(length vars+length grp)ty=ret u->
  NestedPositivity.PosD ops env ctx(NestedPositivity.tele next(length vars+length grp)nf 0 crest kinds fields res)trees->
  ConstructorFieldWalk.U4 kinds nf(closeTelescope fields(length vars+length grp)res)->
  NestedTelescopeAcc.Telescope C M H env model phi ctx w next(length vars+length grp)crest fields->
  exists TB,(forall rho,HoleAccessibility.SmallAt C M w(TB rho))/\
    (forall rho rho',(forall i,TelescopeMaskedBounds.ParamPos(length vars+length grp)(ctxNumParams ctx)i->rho i=rho' i)->TB rho=TB rho')/\
    forall rho,relation rho rho->forall xs,
      HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields(length vars+length grp)fields)xs->
      exists B(g:V->HoleAccessibility.Occ),Families.Subset C B(TB rho)/\
        (forall b,P.mem C b B->HoleAccessibility.Adm q(g b)/\HoleAccessibility.Holds C M H rho(g b))/\
        forall rho',relation rho rho'->(forall b,P.mem C b B->HoleAccessibility.Holds C M H rho'(g b))->
          HoleMonotonicity.SpineFit cval env phi rho'(FlatTelescopeAccessibility.readFields(length vars+length grp)fields)xs.
Proof.
  intros c j cv nf crest ty u kinds fields res trees member ctor stored levels unique arity run inferred sorted deriv unused ih.
  assert(next_depth:hiAt ctx(length next)=length vars+length grp).
  { unfold next,hiAt;rewrite length_app,length_rev;unfold NestedPositivity.grpNews;rewrite length_map;unfold hiAt in depth;lia. }
  pose proof(StoredConstructorReading.names C M H datum env readings)as names.
  destruct(StoredNestedBindings.crest C M H env cval ctx datum syntax lookup vars us ds grp c j cv(length ds)nf crest
    group stored bound frames known run)as[bindings[crest_frame crest_known]].
  pose proof(SourceStoredNestedCrest.framed C M H env model phi ops ctx datum syntax lookup infer sort
    vars us ds grp c j cv(length ds)nf crest ty u group stored bound frames known run inferred sorted)as crest_type.
  assert(new_sat:NestedMonoMotive.Satisfied env model phi(vars++NestedPositivity.grpHoles(length vars)grp)relation).
  { exact(SourceNestedGroupContext.satisfied_group C M H env model phi ctx datum clause signature syntax readings lookup
      vars us ds grp lps group frames checked r satisfied c j cv nf stored levels). }
  assert(newframe:FlatPositivityAcc.AccHoleFrame ctx next(length vars+length grp)q relation).
  { pose proof(proj1 inherited)as agree;rewrite depth in agree.
    pose proof(StoredGroupRelation.frame C M H ctx datum prog us ds grp psi parameters r agree)as ready.
    unfold StoredGroupRelation.StoredGroupRelation.news in ready;rewrite <-depth in ready;exact ready. }
  assert(newfree:w<>0->HoleAccessibility.PtFreeOn C M H q relation).
  { intro positive.
    pose proof(StoredGroupRelation.point_free C M H env ctx cval datum clause syntax lookup
      prog us ds grp psi parameters r names ltac:(rewrite <-depth;exact group)counts
      ltac:(rewrite <-depth;apply free;exact positive)positive)as ready.
    unfold StoredGroupRelation.StoredGroupRelation.news in ready;rewrite <-depth in ready;exact ready. }
  assert(steps:NestedTelescopeAcc.Steps C M H env model phi ctx w next(length vars+length grp)fields q relation).
  { apply(ih(vars++NestedPositivity.grpHoles(length vars)grp));
      [rewrite length_app,StoredNestedContext.holes_length;reflexivity|exact bindings|exact crest_known|
       rewrite next_depth;lia|exact newframe|exact crest_type|exact new_sat|exact newfree| |].
    - apply StoredGroupComparable.symmetric;exact symmetric.
    - apply StoredGroupComparable.left;exact left. }
  assert(domains:FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w relation
    (FlatTelescopeAccessibility.readFields(length vars+length grp)fields)).
  { intros a b[from[to[small[large[related[[X[Y[typed[typed'[-> ->]]]]][-> ->]]]]]]]positive.
    destruct(satisfied from to related)as[old old'];destruct(checked from old)as[sat args].
    pose proof(SourceStoredNestedCrest.typed C M H env model phi ops ctx datum clause signature syntax readings lookup infer sort
      vars us ds grp c j cv(length ds)nf crest ty u group stored eq_refl bound frames known run inferred sorted
      from from X old ltac:(intros a ha;exact(proj1(Forall_forall _ _)args a ha)))as crest_at.
    rewrite levels in crest_at;specialize(crest_at sat typed).
    pose proof(SourceStoredNestedBounds.constructor C M H env model phi ops ctx datum clause signature syntax readings metadata normal
      (length vars)us ds grp c j cv(length ds)nf crest next kinds fields res trees member ctor group frames stored
      ltac:(rewrite levels;exact unique)ltac:(rewrite levels;exact arity)eq_refl run deriv from from X)as ready.
    rewrite levels in ready;exact(ready sat typed crest_at positive). }
  pose proof(NestedFiniteSupport.support C M H env model phi ops ctx normal next nf crest kinds fields res trees)as supports.
  rewrite next_depth in supports;exact(supports deriv crest_frame unused w q relation steps domains).
Qed.
End Bounds.
End SourceNestedConstructorBounds.
Print Assumptions SourceNestedConstructorBounds.constructor.
