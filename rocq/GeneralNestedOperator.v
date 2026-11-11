(** Actual nested constructor operator in the constructed temporary
    model over a previously signed foundation. The complete checker and
    stored-container laws are derived from that prior state. The only
    value input is a fitting common parameter vector; no semantic context,
    monotonicity, accessibility or closed-tuple premise is supplied. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity CoreKnot FormerCheckFacts HoleMono HoleAcc HoleFrame
  SourceKnot SourceServices SourceInstalledInvariant SourceFoundation SourceStoredFoundation
  SourceSignedFoundation SourceSignedContext SourceModelExtension EnvironmentGrowth
  NestedRootData NestedSemanticData NestedConstructorOutputs NestedAcceptedOperator
  GeneralNestedTemporaryKnot SourceNestedBlockAccessibility IndexedCtor IndexedCtorAccess.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralNestedOperator.
Import BlockInstallation BlockPositivity CoreKnot.
Section Accepted.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V))
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Variables(env0 env1:Env)(model0:EnvModel env0)(prior:SourceSignedFoundation.State C M H env0 model0)
  (mode:CheckMode)(fuel:nat)(np:nat)(decl:list ConstantInfo)(rawp p:InductiveBlocks.BlockShape)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(ctors:list(list(ConstantVal*nat)))(sorts:list(list(list Level)))
  (data:list(list NestedRootData.Datum))(indexRows:list(list Level)).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Hypothesis shape_run:InductiveBlocks.blockShape np decl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis verified:verifiedChecks mode=true.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors data.
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors(map(map(NestedConstructorOutputs.output ctx))data)=ret tt.
Definition old:=SourceFoundation.semantic C M H env0 model0
  (SourceStoredFoundation.foundation C M H env0 model0(SourceSignedFoundation.stored C M H env0 model0 prior)).
Definition model1:=GeneralNestedTemporaryKnot.model1 C M H env0 env1 model0 mode fuel rawp p cvs ctx holes data indexRows
  accepted context_run unique old verified.
Local Abbreviation cval1:=(em_cval model1).
Theorem growth:EnvironmentGrowth.Grows env0(em_cval model0)env1 cval1.
Proof. apply GeneralNestedTemporaryKnot.growth. Qed.
Definition foundation:SourceSignedContext.Holds C M H env1 cval1 ctx:=
  SourceSignedContext.former C M H env0 model0 prior ops rawp isRec env1 cvs p ctx holes cval1
    accepted context_run(SourceModelExtension.grows _ _ _ _ growth).
Definition calls phi f:SourceKnot.Sound env1 model1 phi(pureKnot mode f):=
  GeneralNestedTemporaryKnot.sound C M H env0 env1 model0 mode fuel np decl rawp p cvs ctx holes ctors data sorts indexRows
    shape_run accepted context_run unique old verified groups_run alignment phi mode f verified.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv found;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV found);reflexivity. Qed.
Local Opaque model1.
Theorem operator_closed:forall phi base values u,
  (forall m cv,nth_error cvs m=Some cv->HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values)->
  exists l,Tuples.IsClosedTuple C M(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))
    (MemberHoleFrames.indices C M H cval1 env1 phi u ids(HoleMonotonicity.consList values base))
    (IndexedConstructors.operator C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))u
      (MemberHoleFrames.indices C M H cval1 env1 phi u ids(HoleMonotonicity.consList values base))
      (MemberHoleFrames.frame C M H cval1 env1 phi(length(ctxNames ctx))u ids(HoleMonotonicity.consList values base))
      (SourceNestedBlockAccessibility.fields ctx(fun m=>nth m data[]))(SourceNestedBlockAccessibility.results ctx(fun m=>nth m data[])))l.
Proof.
  intros phi base values u fits.
  eapply NestedAcceptedOperator.operator_closed with(env0:=env0)(model0:=model0)(mode:=mode)(fuel:=fuel)
    (np:=np)(decl:=decl)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)(ctors:=ctors)(sorts:=sorts);
    try eassumption.
  - exact index_fields.
  - exact growth.
  - intros cv checked rho;exact(SourceServices.checked_type env0 model0(pureKnot mode fuel)
      (fun psi=>SourceInstalledInvariant.core C M H env0 model0 old psi fuel mode verified)cv checked phi rho).
  - exact foundation.
  - exact(calls phi).
Qed.
Theorem fit_accessible:forall phi base values u,
  (forall m cv,nth_error cvs m=Some cv->HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values)->
  exists A,HoleAccessibility.SmallAt C M(Level_eval phi(ctxSort ctx))A/\
    IndexedConstructorAccess.FitAcc C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))u
      (MemberHoleFrames.indices C M H cval1 env1 phi u ids(HoleMonotonicity.consList values base))
      (MemberHoleFrames.frame C M H cval1 env1 phi(length(ctxNames ctx))u ids(HoleMonotonicity.consList values base))
      (SourceNestedBlockAccessibility.fields ctx(fun m=>nth m data[]))(SourceNestedBlockAccessibility.results ctx(fun m=>nth m data[]))A.
Proof.
  intros phi base values u fits.
  eapply NestedAcceptedOperator.fit_accessible with(env0:=env0)(model0:=model0)(mode:=mode)(fuel:=fuel)
    (np:=np)(decl:=decl)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)(ctors:=ctors)(sorts:=sorts);
    try eassumption.
  - exact index_fields.
  - exact growth.
  - intros cv checked rho;exact(SourceServices.checked_type env0 model0(pureKnot mode fuel)
      (fun psi=>SourceInstalledInvariant.core C M H env0 model0 old psi fuel mode verified)cv checked phi rho).
  - exact foundation.
  - exact(calls phi).
Qed.
End Accepted.
End GeneralNestedOperator.
Print Assumptions GeneralNestedOperator.operator_closed.
