(** Actual nested constructor expressions at future universe instances
    expose their retained payload whenever the result is a proper positive value. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FlatBlockAccess FormerCheckFacts
  AcceptedIndexBounds AcceptedMotiveRange CtorDataExtraction ConstructorBatchFacts
  NestedConstructorConstruction NestedFinalReadings NestedPassFacts SourceInstalledInvariant SourceInstalledResolution
  SourceProjectionTypes SourceLevelInstance SourceModelExtension FrozenConstructorApplications
  CurriedConstructorInstall DeclaredValueLevels SourceDeclaration ConstructorGroupFacts RestrictedIndexBounds CtorCheckFacts NestedDataRows SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceKnot NestedSemanticData NestedStageReadings.
From ConLeche Require Import NestedConstructorReading NestedConstructedFields SourceConstructorInjection
  SourceSpines OpenTyping IndexedCtor SpineModel SourceProjectionInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module NestedRuntimeConstructor.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl rawp q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl rawp q out result).
Local Abbreviation dss:=(NestedConstructorConstruction.data C M H env old mode fuel decl rawp q out result).
Local Abbreviation indexRows:=(NestedConstructorConstruction.index_rows C M H env old mode fuel decl rawp q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl rawp q out result).
Variable final:EnvModel out.
Hypothesis final_growth:SourceModelExtension.Holds
  (InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q))
  (em_cval(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result))out(em_cval final).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(passSorts q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation data:=(NestedSemanticData.table dss).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun m=>Level_eval phi(isorts m)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl rawp q out result.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ facts.
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ facts.
Local Definition alignment:=NestedPassFacts.alignment _ _ _ _ _ _ _ facts.
Local Definition groups_run:=NestedPassFacts.groups _ _ _ _ _ _ _ facts.
Local Definition growth:=NestedConstructorConstruction.first_growth C M H env old mode fuel decl rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Variable prior:SourceSignedFoundation.State C M H env old.
Local Definition old_installed:=SourceFoundation.semantic C M H env old
  (SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Hypothesis verified:verifiedChecks mode=true.
Local Definition accepted:=NestedConstructorConstruction.accepted_run C M H env old mode fuel decl rawp q out result.
Theorem future_head:forall next(model:EnvModel next),
  SourceModelExtension.Holds out(em_cval final)next(em_cval model)->
  forall m cs,m<k->nth_error ctors m=Some cs->forall j cv nf,
  nth_error cs j=Some(cv,nf)->forall phi us,length us=length(ctxLps ctx)->
  SourceProjectionTypes.head(em_cval model)next phi(cv_name cv)us=
  let psi:=UniverseCompare.substFn phi(ctxLps ctx)us in
  CurriedConstructorInstallation.curried C M H cval env1 psi ctx(w psi)(u psi)ids data base
    (FormerCheckFacts.parameters(ctxNumParams ctx)cv)m j.
Proof.
  intros next model extension m cs bound row j cv nf selected phi us count.
  pose proof(proj1(NestedConstructorConstruction.constructor_values C M H env old mode fuel decl rawp q out result
    m cs row j cv nf selected))as found.
  pose proof(SourceModelExtension.lookup _ _ _ _ final_growth _ _ found)as finalFound.
  rewrite(SourceProjectionInvariant.head _ _ _ _ extension _ _ finalFound).
  exact(NestedConstructorReading.head C M H env old mode fuel sourceNp decl rawp q out result final final_growth
    shape verified m cs bound row j cv nf selected phi us count).
Qed.
Theorem positive:forall next(model:EnvModel next),
  SourceModelExtension.Holds out(em_cval final)next(em_cval model)->
  forall m cs,m<k->nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  forall theta rho dep e us target,
  getAppFn e=EConst(cv_name cv)us->length(getAppArgs e)=ctxNumParams ctx+nf->
  WellDenoted(em_cval model)next theta rho(OpenTyping.readAt dep e)->target<>0->
  interp(em_cval model)next theta rho(OpenTyping.readAt dep e)<>P.empty C M->
  interp(em_cval model)next theta rho(OpenTyping.readAt dep e)<>P.pt C M->
  interp(em_cval model)next theta rho(OpenTyping.readAt dep e)=IndexedConstructors.injection C M target j
    (skipn(ctxNumParams ctx)(map(fun a=>interp(em_cval model)next theta rho(OpenTyping.readAt dep a))(getAppArgs e))).
Proof.
  intros next model extension m cs bound row j cv nf selected theta rho dep e us target head count denoted positive nonempty nonpoint.
  pose proof(proj1(NestedConstructorConstruction.constructor_values C M H env old mode fuel decl rawp q out result
    m cs row j cv nf selected))as found.
  pose proof(SourceModelExtension.lookup _ _ _ _
    (SourceModelExtension.trans _ _ _ _ _ _ final_growth extension)_ _ found)as nextFound.
  assert(levels:cv_lparams cv=ctxLps ctx).
  { apply(NestedFinalReadings.levels C M H env old mode fuel sourceNp decl rawp q out result shape cv nf).
    apply in_concat;exists cs;split;[exact(nth_error_In _ _ row)|exact(nth_error_In _ _ selected)]. }
  assert(arity:length us=length(ctxLps ctx)).
  { pose proof denoted as reading;rewrite <-(mkAppN_getApp e),SourceSpines.reading,head in reading.
    destruct(SpineModel.wellDenoted_spine_inv _ _ _ _ _ _ reading)as[headDenoted rest].
    destruct headDenoted as[ci[lookup levelCount]];rewrite nextFound in lookup;inversion lookup;subst ci.
    change(length us=length(cv_lparams cv))in levelCount;rewrite levels in levelCount;exact levelCount. }
  destruct(NestedConstructedFields.arities C M H env old mode fuel decl rawp q out result m cs row j cv nf selected)as[params fields].
  eapply SourceConstructorInjection.positive with(phi:=UniverseCompare.substFn theta(ctxLps ctx)us)
    (cval:=cval)(env:=env1)(ctx:=ctx)(w:=w(UniverseCompare.substFn theta(ctxLps ctx)us))
    (u:=u(UniverseCompare.substFn theta(ctxLps ctx)us))(ids:=ids)(data:=data)(base:=base)
    (pds:=FormerCheckFacts.parameters(ctxNumParams ctx)cv)(name:=cv_name cv)(us:=us)(nf:=nf)(m:=m).
  all:first[eassumption|exact(future_head next model extension m cs bound row j cv nf selected theta us arity)].
Qed.
End Reading.
End NestedRuntimeConstructor.
Print Assumptions NestedRuntimeConstructor.positive.
