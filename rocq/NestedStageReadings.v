(** Actual source services and syntactic support of the full nested stage.
    All retained readings use the constructed first model; no callback
    soundness, raw support or declared-level law is assumed by the caller. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims SourceKnot SourceServices
  FormerCheckFacts FormerLookupFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedBlockMetadata AcceptedDeclaredSupport
  NestedConstructorConstruction NestedPassFacts NestedRootData NestedSemanticData NestedConstructorOutputs NestedConstructorBindings
  SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceInstalledInvariant SourceInstalledResolution
  SourceDataInvariant SourceModelExtension SourceSignedContext SourceResolveCapabilities SourceResolveNative
  SourceFrame SourceVariableBindings ParameterContextBridge NestedAcceptedContexts NestedAcceptedSupport
  CachedBlockStatic EnvironmentGrowth ReadNameSupport DeclaredValueLevels CurriedFormerInstall UnitlikeIndexShape.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStageReadings.
Import BlockInstallation BlockPositivity UniformBlockInstall CoreKnot.
Section Readings.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl rawp q out.
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl rawp q out result).
Local Abbreviation dss:=(NestedConstructorConstruction.data C M H env old mode fuel decl rawp q out result).
Local Abbreviation rows:=(NestedConstructorConstruction.index_rows C M H env old mode fuel decl rawp q out result).
Local Abbreviation model1:=(NestedConstructorConstruction.first C M H env old mode fuel decl rawp q out result).
Local Abbreviation cval:=(em_cval model1).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sorts:=(passSorts q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation data:=(NestedSemanticData.table dss).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl rawp q out result.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ facts.
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ facts.
Local Definition alignment:=NestedPassFacts.alignment _ _ _ _ _ _ _ facts.
Local Definition groups_run:=NestedPassFacts.groups _ _ _ _ _ _ _ facts.
Local Definition absolute:=NestedPassFacts.absolute _ _ _ _ _ _ _ facts.
Local Definition uniform:=NestedPassFacts.uniform _ _ _ _ _ _ _ facts.
Local Definition growth:=NestedConstructorConstruction.first_growth C M H env old mode fuel decl rawp q out result.
Local Definition accepted:=NestedConstructorConstruction.accepted_run C M H env old mode fuel decl rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Variable prior:SourceSignedFoundation.State C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Definition foundation0:=SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior).
Definition installed:=SourceFoundation.semantic C M H env old foundation0.
Definition resolution:=SourceFoundation.resolution C M H env old foundation0.
Definition foundation1:SourceSignedContext.Holds C M H env1 cval ctx:=
  SourceSignedContext.former C M H env old prior ops rawp isRec env1 cvs p ctx holes cval block_run context_run
    (SourceModelExtension.grows _ _ _ _ growth).
Definition calls0 phi f:=SourceInstalledInvariant.core C M H env old installed phi f mode verified.
Definition calls1 phi f:=NestedConstructorConstruction.first_calls C M H env old mode fuel decl rawp q out result phi mode f verified.
Definition types phi cv checked rho:=SourceServices.checked_type env old(pureKnot mode fuel)(fun psi=>calls0 psi fuel)cv checked phi rho.
Definition equal_old:=SourceServices.defeq env old(pureKnot mode fuel)(fun psi=>calls0 psi fuel).
Definition types_current phi cv checked rho:=SourceServices.checked_type env1 model1(pureKnot mode fuel)(fun psi=>calls1 psi fuel)cv checked phi rho.
Definition infer_current:=SourceServices.infer env1 model1(pureKnot mode fuel)(fun psi=>calls1 psi fuel).
Definition sort_current:=SourceServices.sort env1 model1(pureKnot mode fuel)(fun psi=>calls1 psi fuel).
Definition equal_current:=SourceServices.defeq env1 model1(pureKnot mode fuel)(fun psi=>calls1 psi fuel).
Definition normal phi:=SourceKnot.whnf_sound env1 model1 phi(pureKnot mode fuel)(calls1 phi fuel).
Lemma names:map cv_name cvs=ctxNames ctx.
Proof. exact(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run). Qed.
Lemma names_unique:NoDup(ctxNames ctx).
Proof. destruct(checkBlock_run _ _ _ _ _ accepted)as[ctors[names more]];exact(NestedPassFacts.names_unique _ _ _ _ _ _ _ facts names). Qed.
Lemma constructors_unique:Name_nodup(map(fun ca=>cv_name(fst ca))(concat ctors))=true.
Proof. destruct(checkBlock_run _ _ _ _ _ accepted)as[ctors[more]];exact(NestedPassFacts.constructors_unique _ _ _ _ _ _ _ facts ctors). Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv selected;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV selected);reflexivity. Qed.
Lemma static:CachedBlockStatic.Holds env.
Proof.
  constructor;[exact(SourceInstalledInvariant.scoped C M H env old installed)|exact(SourceInstalledInvariant.rules C M H env old installed)|
    exact(SourceInstalledInvariant.rhs C M H env old installed)|exact(SourceInstalledInvariant.table_scope C M H env old installed)].
Qed.
Lemma native:SourceResolveNative.Installed env.
Proof. exact(SourceResolveCapabilities.certified env old(SourceInstalledInvariant.structural C M H env old installed)(SourceInstalledInvariant.wf C M H env old installed)). Qed.
Lemma resolved:forall m,m<k->ReadNameSupport.Support env ctx ids data(pds m).
Proof.
  eapply NestedConstructorBindings.resolved with(mode:=mode)(fuel:=fuel)(env1:=env1)(sourceNp:=sourceNp)(sourceDecl:=decl)
    (rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)(ctors:=ctors)(checkedSorts:=sorts).
  all:first[eassumption|exact block_run|exact context_run|exact names_unique|exact index_fields|exact alignment|exact groups_run|
    exact uniform|exact absolute|exact resolution|exact native|exact static|
    exact(SourceDataInvariant.table_presence _ _(SourceInstalledInvariant.data C M H env old installed))].
Qed.
Lemma raw_framed:forall m d,In d(nth m dss[])->SourceFrame.Frame(hiAt ctx 0)(NestedRootData.crest d).
Proof.
  eapply NestedConstructorBindings.raw_framed with(env0:=env)(sourceNp:=sourceNp)(sourceDecl:=decl)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(ids:=ids)(ctors:=ctors)(checkedSorts:=sorts).
  all:first[eassumption|exact block_run|exact context_run|exact names_unique|exact index_fields|exact alignment|exact groups_run].
Qed.
Lemma declared:forall m,m<k->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(pds m).
Proof.
  eapply NestedConstructorBindings.declared with(env0:=env)(model1:=model1)(sourceNp:=sourceNp)(sourceDecl:=decl)
    (rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)(ctors:=ctors)(checkedSorts:=sorts).
  all:first[eassumption|exact block_run|exact context_run|exact names_unique|exact index_fields|exact alignment|exact groups_run|
    exact absolute|exact normal].
Qed.
Lemma parameter_length:forall m,m<k->length(pds m)=ctxNumParams ctx.
Proof. exact(UnitlikeIndexShape.parameters_length ops env env1 rawp p isRec cvs ctx holes block_run context_run). Qed.
Lemma known:forall m d,In d(nth m dss[])->SourceVariableBindings.Known(ctxParams ctx++holes)(NestedRootData.crest d).
Proof.
  eapply NestedAcceptedContexts.known with(ops:=ops)(env0:=env)(np:=sourceNp)(decl:=decl)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(ids:=ids)(ctors:=ctors)(sorts:=sorts).
  all:first[eassumption|exact block_run|exact context_run|exact names_unique|exact index_fields|exact alignment|exact groups_run].
Qed.
Lemma annotated:forall phi m d,In d(nth m dss[])->
  ParameterContextBridge.FramedType cval env1 phi(SourceVariableBindings.ContextOf(ctxParams ctx++holes))(hiAt ctx 0)(NestedRootData.crest d).
Proof.
  intro phi;eapply NestedAcceptedContexts.framed with(env0:=env)(np:=sourceNp)(decl:=decl)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(ids:=ids)(ctors:=ctors)(sorts:=sorts).
  all:first[eassumption|exact block_run|exact context_run|exact names_unique|exact index_fields|exact alignment|exact groups_run|
    exact(infer_current phi)|exact(sort_current phi)].
Qed.
End Readings.
End NestedStageReadings.
Print Assumptions NestedStageReadings.annotated.
