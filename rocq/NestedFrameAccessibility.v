(** Full reached-frame accessibility motive. The bound is invariant on
    the finite outer parameter positions; stored payload level agreement
    is a conclusion of the actual nested-key checks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Syntax Denotes Semantics
  BlockPositivity OpenTyping HoleMono HoleAcc FlatPosAcc SourceFrame SourceVariableBindings SourceOpenBindings
  NestedSubstitutionReading NestedMonoMotive StoredLfpDatum StoredFormerSignature StoredFormerSyntax
  StoredConstructorReading StoredContainerCoverage StoredContainerGroup LevelCompare
  NestedHolePositions NestedComparableRelation TelescopeMaskedBounds.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFrameAccessibility.
Import BlockPositivity OpenTyping.
Section Motive.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition Out(w:nat)(ctx:NestCtx)(prog:list NestHole)(datum:StoredLfpDatum.Data V)
  (psi:Name->nat)(parameters:(nat->V)->nat->V)(r:@HoleMonotonicity.FrameRel V):Prop:=
  exists A,(forall rho,HoleAccessibility.SmallAt C M w(A rho))/\
    (forall rho rho',(forall i,TelescopeMaskedBounds.ParamPos(hiAt ctx(length prog))(ctxNumParams ctx)i->rho i=rho' i)->A rho=A rho')/\
    forall rho rho0,r rho rho0->forall c,c<StoredLfpDatum.members datum->forall t,
      P.mem C t(StoredLfpDatum.indices C M H datum psi(parameters rho)c)->forall x,
      P.mem C x(P.app C M(StoredLfpDatum.carrier C M H datum psi(parameters rho)c)t)->
      exists B(g:V->HoleAccessibility.Occ),Families.Subset C B(A rho)/\
        (forall b,P.mem C b B->HoleAccessibility.Adm(NestedHolePositions.Q ctx prog(hiAt ctx(length prog)))(g b)/\
          HoleAccessibility.Holds C M H rho(g b))/\
        forall rho',r rho rho'->(forall b,P.mem C b B->HoleAccessibility.Holds C M H rho'(g b))->
          P.mem C x(P.app C M(StoredLfpDatum.carrier C M H datum psi(parameters rho')c)t).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ctx:NestCtx)(w:nat).
Local Abbreviation cval:=(em_cval model).
Definition Frame(prog:list NestHole)(us:list Level)(ds:list Expr)(grp:list(Name*Expr)):Prop:=
  forall datum,
  StoredLfpDatum.Clause C M H datum cval->StoredFormerSignature.Holds C M H datum cval->
  StoredFormerSyntax.Holds env cval datum->StoredConstructorReading.Holds C M H datum env->
  StoredContainerCoverage.BlockOk env ctx datum->
  StoredContainerGroup.Facts ctx datum(hiAt ctx(length prog))us ds grp->
  forall vars,length vars=hiAt ctx(length prog)->SourceOpenBindings.Bound vars->
  Forall(SourceFrame.Frame(length vars))ds->Forall(SourceVariableBindings.Known vars)ds->
  exists lps,NoDup lps/\length us=length lps/\
    (forall psi,length(StoredLfpDatum.params datum psi)=length ds)/\
    (forall m,m<StoredLfpDatum.members datum->exists cv caps,
      Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)/\cv_lparams cv=lps)/\
    StoredLfpDatum.level datum(UniverseCompare.substFn phi lps us)=w/\
    forall r,FlatPositivityAcc.AccHoleFrame ctx prog(length vars)(NestedHolePositions.Q ctx prog(length vars))r->
    NestedMonoMotive.Satisfied env model phi vars r->
    (w<>0->HoleAccessibility.PtFreeOn C M H(NestedHolePositions.Q ctx prog(length vars))r)->
    NestedComparableRelation.Symmetric r->NestedComparableRelation.LeftReflexive r->
    Out w ctx prog datum(UniverseCompare.substFn phi lps us)
      (fun rho=>HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(length vars)rho ds)rho)r.
End Motive.
End NestedFrameAccessibility.
