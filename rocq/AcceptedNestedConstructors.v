(** The actual complete source block run constructs its exact named
    former/constructor stage, with full nested positivity and retained
    auxiliary table provenance. Both models and their assignments are
    produced here; recursor/table laws are deliberately a later stage. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FormerCheckFacts AcceptedIndexBounds AcceptedMotiveRange
  HoleAcc EnvironmentGrowth SourceInstalledInvariant SourceFoundation SourceStoredFoundation SourceSignedFoundation
  SourceKnot NestedConstructorServices CachedBlockStatic NestedRootData NestedSemanticData NestedPassFacts GeneralNestedTemporaryKnot GeneralNestedConstructorStage
  CurriedFormerInstall CurriedConstructorInstall.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedNestedConstructors.
Import BlockInstallation BlockPositivity UniformBlockInstall CoreKnot.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition Construction env0(model0:EnvModel env0)(q:BlockPass)(ctx:NestCtx)(data:list(list NestedRootData.Datum))(indexRows:list(list Level)):=
  let ids:=fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m(passFormers q)InductiveBlocks.defaultCV)in
  let isorts:=AcceptedIndexBounds.level ctx indexRows in
  let env2:=InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)in
  exists(first:EnvModel(passEnv q))(second:EnvModel env2),
    EnvironmentGrowth.Grows env0(em_cval model0)(passEnv q)(em_cval first)/\
    EnvironmentGrowth.Grows(passEnv q)(em_cval first)env2(em_cval second)/\
    (forall phi md f,verifiedChecks md=true->SourceKnot.Sound(passEnv q)first phi(pureKnot md f))/\
    (forall phi md f,verifiedChecks md=true->SourceKnot.Sound env2 second phi(pureKnot md f))/\
    (forall m name,nth_error(ctxNames ctx)m=Some name->forall phi,
      em_cval first name phi=CurriedFormerInstallation.curried C M H(em_cval model0)env0 phi ctx(Level_eval phi(ctxSort ctx))
        (fun t=>Level_eval phi(isorts t))ids(NestedSemanticData.table data)(fun _=>P.empty C M)(AcceptedMotiveRange.parameters(passFormers q)ctx m)m)/\
    forall m cs,nth_error(passCtors q)m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
      Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf)/\forall phi,
      em_cval second(cv_name cv)phi=CurriedConstructorInstallation.curried C M H(em_cval first)(passEnv q)phi ctx(Level_eval phi(ctxSort ctx))
        (fun t=>Level_eval phi(isorts t))ids(NestedSemanticData.table data)(fun _=>P.empty C M)(FormerCheckFacts.parameters(ctxNumParams ctx)cv)m j.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V))
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Variables(env:Env)(model:EnvModel env)(prior:SourceSignedFoundation.State C M H env model)(mode:CheckMode)(fuel:nat)
  (np:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape).
Local Abbreviation ops:=(opsAt mode fuel).
Hypothesis shape:InductiveBlocks.blockShape np decl=Some raw.
Hypothesis verified:verifiedChecks mode=true.
Definition old:=SourceFoundation.semantic C M H env model
  (SourceStoredFoundation.foundation C M H env model(SourceSignedFoundation.stored C M H env model prior)).
Lemma static:CachedBlockStatic.Holds env.
Proof.
  constructor;[exact(SourceInstalledInvariant.scoped C M H env model old)|exact(SourceInstalledInvariant.rules C M H env model old)|
    exact(SourceInstalledInvariant.rhs C M H env model old)|exact(SourceInstalledInvariant.table_scope C M H env model old)].
Qed.
Theorem from_facts:forall q ctx holes data indexRows,
  Name_nodup(InductiveBlocks.memberNames raw)=true->Name_nodup(map(fun ca=>cv_name(fst ca))(InductiveBlocks.allCtors raw))=true->
  NestedPassFacts.Facts ops env raw q ctx holes data->Construction env model q ctx data indexRows.
Proof.
  intros q ctx holes data indexRows names constructors facts.
  pose proof(NestedPassFacts.formers _ _ _ _ _ _ _ facts)as former_run.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ facts)as context_run.
  pose proof(NestedPassFacts.names_unique _ _ _ _ _ _ _ facts names)as unique.
  pose proof(NestedPassFacts.constructors_unique _ _ _ _ _ _ _ facts constructors)as ctor_unique.
  pose proof(NestedPassFacts.groups _ _ _ _ _ _ _ facts)as groups_run.
  pose proof(NestedPassFacts.alignment _ _ _ _ _ _ _ facts)as matching.
  pose proof(NestedPassFacts.uniform _ _ _ _ _ _ _ facts)as uniform.
  pose proof(NestedPassFacts.absolute _ _ _ _ _ _ _ facts)as absolute.
  set(first:=GeneralNestedTemporaryKnot.model1 C M H env(passEnv q)model mode fuel raw(passShape q)(passFormers q)ctx holes data indexRows
    former_run context_run unique old verified).
  set(second:=GeneralNestedConstructorStage.model2 C M H TupleExt TreeMeta OccChoice env(passEnv q)model prior mode fuel np decl
    raw(passShape q)(passFormers q)ctx holes indexRows(passCtors q)(passSorts q)data
    shape former_run context_run unique ctor_unique verified groups_run matching uniform absolute).
  unfold Construction.
  exists first,second;split;[apply GeneralNestedConstructorStage.growth01|split;[apply GeneralNestedConstructorStage.growth12|]].
  split.
  - intros phi md f verified';unfold first.
    eapply GeneralNestedTemporaryKnot.sound with(sourceNp:=np)(sourceDecl:=decl)(ctors:=passCtors q)(sorts:=passSorts q);
      eassumption.
  - split.
    + intros phi md f verified';unfold second;apply NestedConstructorServices.sound;exact verified'.
    + split;[apply GeneralNestedConstructorStage.assignments|apply GeneralNestedConstructorStage.constructors].
Qed.
Theorem checked:forall out,checkBlock ops env decl raw=ret out->
  exists q ctx holes data indexRows,
    checkBlockPass ops env raw(InductiveBlocks.blockRawRec raw)=ret q/\checkBlockTail ops decl q=ret out/\
    checkBlockIdxSorts ops(passEnv q)(passShape q)(combine(InductiveBlocks.bs_members(passShape q))(passFormers q))=ret indexRows/\
    NestedPassFacts.Facts ops env raw q ctx holes data/\Construction env model q ctx data indexRows.
Proof.
  intros out run;destruct(checkBlock_run _ _ _ _ _ run)as[ctor_unique[names[q[pass_run tail_run]]]].
  destruct(NestedPassFacts.extract mode fuel env raw q static(FormerCheckFacts.name_nodup_true _ names)pass_run)as[ctx[holes[data facts]]].
  destruct(checkBlockTail_run _ _ _ _ tail_run)as[indexRows[recs[index_run rest]]].
  exists q,ctx,holes,data,indexRows;split;[exact pass_run|split;[exact tail_run|split;[exact index_run|split;[exact facts|]]]].
  exact(from_facts q ctx holes data indexRows names ctor_unique facts).
Qed.
End Constructed.
End AcceptedNestedConstructors.
Print Assumptions AcceptedNestedConstructors.checked.
