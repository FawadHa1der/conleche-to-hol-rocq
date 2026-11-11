(** All actual checker callbacks in the constructed nested constructor
    environment follow from the prior signed foundation and executed
    declaration checks. The model is exactly the constructor installation
    witness, so its named values remain available to later recursor proofs. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity CoreKnot FormerCheckFacts AcceptedIndexBounds AcceptedMotiveRange
  HoleAcc EnvironmentGrowth SourceKnot SourceSignedFoundation GeneralNestedConstructorStage
  GeneralNestedConstructorKnot NestedRootData NestedSemanticData NestedConstructorOutputs.
Import ListNotations.
Unset Implicit Arguments.
Module NestedConstructorServices.
Import BlockInstallation BlockPositivity CoreKnot.
Section Services.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V))
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Variables(env0 env1:Env)(model0:EnvModel env0)(prior:SourceSignedFoundation.State C M H env0 model0)
  (mode:CheckMode)(fuel:nat)(np:nat)(decl:list ConstantInfo)(rawp p:InductiveBlocks.BlockShape)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(indexRows:list(list Level))(ctors:list(list(ConstantVal*nat)))
  (sorts:list(list(list Level)))(data:list(list NestedRootData.Datum)).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun q=>Level_eval phi(isorts q)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Hypothesis shape_run:InductiveBlocks.blockShape np decl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis ctor_unique:Name_nodup(map(fun ca=>cv_name(fst ca))(concat ctors))=true.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors data.
Hypothesis uniform:nestUniform ctx ctors=ret tt.
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors(map(map(NestedConstructorOutputs.output ctx))data)=ret tt.
Definition model2:=GeneralNestedConstructorStage.model2 C M H TupleExt TreeMeta OccChoice env0 env1 model0 prior mode fuel np decl rawp p cvs ctx holes indexRows ctors sorts data
  shape_run accepted context_run unique ctor_unique verified groups_run alignment uniform abs_run.
Theorem sound:forall phi mode' fuel',verifiedChecks mode'=true->
  SourceKnot.Sound (InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1)model2 phi(pureKnot mode' fuel').
Proof.
  intros phi mode' fuel' checked.
  eapply GeneralNestedConstructorKnot.sound with(env0:=env0)(model0:=model0)(mode:=mode)(fuel:=fuel)
    (old:=GeneralNestedConstructorStage.old C M H env0 model0 prior)(sourceNp:=np)(sourceDecl:=decl)(rawp:=rawp)(p:=p)(cvs:=cvs)(holes:=holes)(dss:=data)(sorts:=sorts)(indexRows:=indexRows);
    try eassumption.
  - apply GeneralNestedConstructorStage.growth12.
  - intros m cs member j cv nf constructor.
    exact(proj1(GeneralNestedConstructorStage.constructors C M H TupleExt TreeMeta OccChoice env0 env1 model0 prior mode fuel np decl rawp p cvs ctx holes indexRows ctors sorts data
  shape_run accepted context_run unique ctor_unique verified groups_run alignment uniform abs_run m cs member j cv nf constructor)).
Qed.
End Services.
End NestedConstructorServices.
Print Assumptions NestedConstructorServices.sound.
