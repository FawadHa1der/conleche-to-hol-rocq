(** Actual retained source supports preserve the complete stored constructor fit, including its result indices. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity OpenTyping HoleMono HoleAcc FlatPosAcc FlatTeleAcc FieldWalkFacts
  SourceFrame SourceClaims SourceFramedReading SourceVariableBindings SourceOpenBindings ParameterContextBridge
  NestedPosDeriv NestedMonoMotive NestedTelescopeAcc NestedFiniteSupport TelescopeMaskedBounds
  NestedComparableRelation NestedAccessibilityRelation NestedHolePositions NestedSubstitutionReading
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  StoredContainerGroup StoredGroupValues StoredGroupRelation StoredGroupComparable StoredNestedBindings StoredNestedContext
  SourceNestedGroupContext SourceStoredNestedCrest SourceStoredNestedBounds Tuple AccessGroups StoredJointAccess StoredGroupMixedValues
  SourceNestedConstructorBounds SourceStoredNestedConstructor SourceNestedFitTransfer.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedConstructorAccess.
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
  c<StoredLfpDatum.members datum->j<StoredLfpDatum.constructorCount datum c->
  StoredConstructorReading.Entry C M H datum env c j cv(length ds)nf->cv_lparams cv=lps->
  NoDup lps->length us=length lps->
  nestCrest(map fst grp)us ds(NestedPositivity.grpHoles(length vars)grp)(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
  opInfer ops env(length vars+length grp)crest=ret ty->opEnsureSort ops env(length vars+length grp)ty=ret u->
  NestedPositivity.PosD ops env ctx(NestedPositivity.tele next(length vars+length grp)nf 0 crest kinds fields res)trees->
  ConstructorFieldWalk.U4 kinds nf(closeTelescope fields(length vars+length grp)res)->
  forallb(fun e=>negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)(length vars+length grp)e))(getAppArgs res)=true->
  NestedTelescopeAcc.Telescope C M H env model phi ctx w next(length vars+length grp)crest fields->
  exists TB,(forall rho,HoleAccessibility.SmallAt C M w(TB rho))/\
    (forall rho rho',(forall i,TelescopeMaskedBounds.ParamPos(length vars+length grp)(ctxNumParams ctx)i->rho i=rho' i)->TB rho=TB rho')/\
    forall rho rho0,r rho rho0->forall X,
      Tuples.InTupleSpace C M w(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi(parameters rho))X->
      forall t xs,StoredLfpDatum.Fits C M H datum psi(parameters rho)
        (StoredJointAccess.mixed C M H datum psi parameters(fun m=>m<StoredLfpDatum.members datum)rho X)t c j xs->
      exists B(g:V->HoleAccessibility.Occ),Families.Subset C B
        (TB(HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp(parameters rho)X)rho))/\
        (forall b,P.mem C b B->HoleAccessibility.Adm q(g b)/\
          HoleAccessibility.Holds C M H(HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp(parameters rho)X)rho)(g b))/\
        forall rho' Y,r rho rho'->
          Tuples.InTupleSpace C M w(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi(parameters rho'))Y->
          (forall b,P.mem C b B->HoleAccessibility.Holds C M H
            (HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp(parameters rho')Y)rho')(g b))->
          StoredLfpDatum.Fits C M H datum psi(parameters rho')
            (StoredJointAccess.mixed C M H datum psi parameters(fun m=>m<StoredLfpDatum.members datum)rho' Y)t c j xs.
Proof.
  intros c j cv nf crest ty u kinds fields res trees member ctor stored levels unique arity run inferred sorted deriv unused guard ih.
  assert(cwidth:c<StoredLfpDatum.width datum)by(pose proof(StoredLfpDatum.members_first C M H datum cval clause);lia).
  destruct(SourceNestedConstructorBounds.constructor C M H env model phi ops ctx datum clause signature syntax readings metadata lookup
    infer sort normal vars prog us ds grp lps depth group bound frames known counts checked r inherited satisfied free symmetric left
    c j cv nf crest ty u kinds fields res trees cwidth ctor stored levels unique arity run inferred sorted deriv unused ih)
    as[TB[small[uniform support]]].
  exists TB;split;[exact small|split;[exact uniform|]].
  intros rho rho0 related X typed t xs fit.
  pose proof(StoredConstructorReading.names C M H datum env readings)as names.
  set(mix:=StoredJointAccess.mixed C M H datum psi parameters(fun m=>m<StoredLfpDatum.members datum)).
  assert(mixed:forall a Y,Tuples.InTupleSpace C M w(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi(parameters a))Y->
    Tuples.InTupleSpace C M w(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi(parameters a))(mix a Y)).
  { intros a Y candidate;exact(StoredJointAccess.mixed_typed C M H datum psi parameters
      (fun m=>m<StoredLfpDatum.members datum)a Y candidate). }
  assert(same:forall a Y,HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp(parameters a)(mix a Y))a=
    HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp(parameters a)Y)a).
  { intros a Y;exact(StoredGroupMixedValues.frame C M H ctx datum(length vars)us ds grp names group psi(parameters a)a Y). }
  assert(admitted:forall a b X Y,r a b->
    Tuples.InTupleSpace C M w(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi(parameters a))X->
    Tuples.InTupleSpace C M w(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi(parameters b))Y->
    relation(HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp(parameters a)X)a)
      (HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp(parameters b)Y)b)).
  { intros a b A B rel ha hb;exists a,b,(StoredGroupValues.values C M H datum psi grp(parameters a)A),
      (StoredGroupValues.values C M H datum psi grp(parameters b)B);split;[exact rel|split;[exists A,B;auto|auto]]. }
  destruct(satisfied rho rho0 related)as[old _];destruct(checked rho old)as[sat args].
  pose proof(SourceStoredNestedConstructor.constructor C M H env model phi ops ctx datum clause signature syntax readings metadata lookup
    infer sort normal vars us ds grp c j cv(length ds)nf crest ty u next kinds fields res trees group bound frames known stored
    ltac:(rewrite levels;exact unique)ltac:(rewrite levels;exact arity)eq_refl run inferred sorted deriv rho rho(mix rho X)
    old ltac:(intros a ha;exact(proj1(Forall_forall _ _)args a ha)))as normal_fit.
  rewrite levels in normal_fit;specialize(normal_fit sat(mixed rho X typed)xs).
  assert(fitted:HoleMonotonicity.SpineFit cval env phi
    (HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp(parameters rho)X)rho)
    (FlatTelescopeAccessibility.readFields(length vars+length grp)fields)xs).
  { rewrite <-(same rho X);exact(proj2 normal_fit(proj1(proj2 fit))). }
  destruct(support _ (admitted rho rho X X(left rho rho0 related)typed typed)xs fitted)as[B[g[bounded[items keep]]]].
  exists B,g;split;[exact bounded|split;[exact items|]].
  intros rho' Y rel typed' holds.
  destruct(satisfied rho rho' rel)as[_ old'];destruct(checked rho' old')as[sat' args'].
  pose proof(keep _ (admitted rho rho' X Y rel typed typed')holds)as normal_target.
  assert(agreement:HoleMonotonicity.AgreesOff relation
    (HoleMonotonicity.closedHoles(length vars+length grp)(ctxNumParams ctx)(length vars+length grp))).
  { pose proof(proj1 inherited)as agree;rewrite depth in agree.
    pose proof(StoredGroupRelation.frame C M H ctx datum prog us ds grp psi parameters r agree)as ready.
    unfold StoredGroupRelation.StoredGroupRelation.news in ready;rewrite <-depth in ready.
    pose proof(proj1 ready)as result.
    assert(next_depth:hiAt ctx(length next)=length vars+length grp).
    { unfold next,hiAt;rewrite length_app,length_rev;unfold NestedPositivity.grpNews;rewrite length_map;unfold hiAt in depth;lia. }
    change(HoleMonotonicity.AgreesOff relation(HoleMonotonicity.closedHoles(length vars+length grp)(ctxNumParams ctx)(hiAt ctx(length next))))in result.
    rewrite next_depth in result;exact result. }
  pose proof(SourceNestedFitTransfer.constructor C M H env model phi ops ctx datum clause signature syntax readings metadata lookup
    infer sort normal vars us ds grp c j cv(length ds)nf crest ty u next kinds fields res trees group member stored bound frames known
    ltac:(rewrite levels;exact unique)ltac:(rewrite levels;exact arity)eq_refl run inferred sorted deriv guard relation agreement
    rho rho' rho rho'(mix rho X)(mix rho' Y)old old'
    ltac:(intros a ha;exact(proj1(Forall_forall _ _)args a ha))
    ltac:(intros a ha;exact(proj1(Forall_forall _ _)args' a ha)))as transfer.
  rewrite levels in transfer;apply(transfer sat sat'(mixed rho X typed)(mixed rho' Y typed')
    (admitted rho rho'(mix rho X)(mix rho' Y)rel(mixed rho X typed)(mixed rho' Y typed'))t xs fit).
  exact(eq_ind_r(fun target=>HoleMonotonicity.SpineFit cval env phi target
    (FlatTelescopeAccessibility.readFields(length vars+length grp)fields)xs)normal_target(same rho' Y)).
Qed.
End Bounds.
End SourceNestedConstructorAccess.
Print Assumptions SourceNestedConstructorAccess.constructor.
