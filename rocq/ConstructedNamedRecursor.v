(** An actual named recursor model with a source-constructed finite slot
    table. A single table is selected before quantifying universe valuations,
    so all installed values use the same graph syntax. Existential choices
    stay in Prop, and all accessibility metatheory/regime premises remain
    explicit. Stored RHS reduction contracts are not claimed here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatBlockAccess
  FormerCheckFacts BlockHoleFacts CtorReturn FieldInvariants CurriedFormerInstall CurriedConstructorInstall
  AssignedFormerApplications AcceptedPrefixParameters AcceptedMotiveRange FormerReplacementReading
  AcceptedSelectedMinor AcceptedPrefixApplications RecordedMinorSelection AcceptedRecursorStages
  BlockRecCheck FlatRecordedData ConstructorBatchFacts ConstructorGroupFacts CtorDataExtraction
  ClassOwnMetadata ClassMajorFacts ClassMotiveOrder ClassCtorFacts ClassFieldBounds
  BlockPrefixPositions BlockPrefixBindings GeneratedSlotList GeneratedSlotModel RecursiveMinor FlatRecursor TupleTower
  ResolvedBlockValues DeclaredValueLevels EnvironmentGrowth SourceClaims
  AcceptedMotiveModel FrozenBlockRecursor HoleAcc Access U4Slots
  AcceptedMinorModel FrozenRecursorInvariance GeneratedDeclarationTyping EnvExtend BlockRecursorFacts GrowingReading
  NamedBlockRecursor FiniteAcceptedSlots.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructedNamedRecursor.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Minor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(model2:EnvModel env2)
  (ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(g:ClassGen)(pre:list Expr)(isorts:nat->Level)(ids:nat->list Expr)
  (dss:list(list FlatBlockAccessibility.CtorDatum))(base:nat->V).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Local Abbreviation cval2:=(em_cval model2).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w psi:=(Level_eval psi(ctxSort ctx)).
Local Abbreviation u psi:=(fun q=>Level_eval psi(isorts q)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis growth12:EnvironmentGrowth.Grows env1 cval1 env2 cval2.
Hypothesis defeq:forall phi dep a b,opDefEq ops env0 dep a b=ret true->SourceClaims.DefEq env0 model0 phi dep a b.
Hypothesis types:forall phi cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\ IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis gen_np:genNumParams g=ctxNumParams ctx.
Hypothesis prefix_run:prefixBinders g=Some pre.
Hypothesis resolved:forall m,m<k->ResolvedBlockValues.Support env0 ctx ids data(pds m).
Hypothesis declared:forall m,m<k->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(pds m).
Hypothesis sort_declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Hypothesis indices_declared:forall q,q<k->Level_allParamsDefined(ctxLps ctx)(isorts q)=true.
Hypothesis metadata:forall m name,nth_error(ctxNames ctx)m=Some name->exists ci,
  Env_find env1 name=Some ci /\ cv_lparams(toConstantVal ci)=ctxLps ctx.
Hypothesis assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall psi,
  cval1 name psi=CurriedFormerInstallation.curried C M H cval0 env0 psi ctx(w psi)(u psi)ids data base(pds m)m.
Variables(ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))
  (sortss:nat->list(list Level))(rd:ClassRead)(initial ms:list TargetMajor)(prop large:bool).
Local Abbreviation table:=(FlatRecordedData.block ctx ctors dss).
Local Abbreviation ctorParams cv:=(FormerCheckFacts.parameters(ctxNumParams ctx)cv).
Hypothesis gen_classes:genClasses g=ms.
Hypothesis gen_slots:genSlots g=readSlots rd.
Hypothesis classes_run:checkBlockClasses ops env1 p(ctxParams ctx)ctors=ret(rd,initial).
Hypothesis normals_run:classesNfs ops env2 p(map cv_type cvs)table initial=ret ms.
Hypothesis classctors_run:classesCtors ops env2 p(map cv_type cvs)rd ms 0 ms=ret(genCtors g).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis unique:NoDup(map(fun ca=>cv_name(fst ca))(concat ctors)).
Hypothesis names_unique:Name_nodup(ctxNames ctx)=true.
Hypothesis ctor_runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop large
    (nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,sortss m).
Hypothesis levels:forall cv nf,In(cv,nf)(concat ctors)->cv_lparams cv=ctxLps ctx.
Hypothesis ctor_support:forall cv nf,In(cv,nf)(concat ctors)->ResolvedBlockValues.Support env1 ctx ids data(ctorParams cv).
Hypothesis ctor_declared:forall cv nf,In(cv,nf)(concat ctors)->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(ctorParams cv).
Hypothesis ctor_values:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf) /\ forall psi,
  cval2(cv_name cv)psi=CurriedConstructorInstallation.curried C M H cval1 env1 psi ctx(w psi)(u psi)ids data base(ctorParams cv)m j.
Hypothesis defeq_current:forall phi dep a b,opDefEq ops env1 dep a b=ret true->SourceClaims.DefEq env1 model1 phi dep a b.
Hypothesis types_current:forall phi cv,checkConstantVal ops env1 cv=ret tt->forall rho,
  WellDenoted cval1 env1 phi rho(cv_type cv) /\ IsTy(interp cval1 env1 phi rho(cv_type cv)).
Hypothesis whnf:forall phi,WhnfTypeReading cval1 env1 phi ops.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis graded:forall phi values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->GradedOn cval1 env1 phi
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis index_props:forall phi values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->u phi m=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval1 env1 phi
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)).
Variables(formerTys:list Expr).
Hypothesis gen_types:genFormerTys g=formerTys.
Hypothesis former_types:resultMapM(classFormerTy env2 cvs)ms=ret formerTys.
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis sized:forall phi values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi(w phi)
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Hypothesis regime:forall phi,Level_eval phi(genElim g)=0 \/ w phi<>0.
Hypothesis prefix_eq:genPrefix g=pre.
Hypothesis prefix_scope:ConstructorU4Slots.FieldsScoped 0 pre.
Hypothesis infer_calls:forall phi e ty,opInfer ops env2 0 e=ret ty->SourceClaims.Full env2 model2 phi 0 e ty.
Hypothesis sort_calls:forall phi ty u,opEnsureSort ops env2 0 ty=ret u->SourceClaims.Red env2 model2 phi 0 ty(ESort u).
Variables(c m:nat)(rc:InductiveBlocks.RecShape)(incoming cv:ConstantVal)(storedRules:list RecRule).
Hypothesis own_member:majorMember(nth c ms defaultMajor)=Some m.
Hypothesis member:m<k.
Hypothesis type_run:classRecTyOk ops env2 g(InductiveBlocks.blockK p)rc incoming c=ret cv.
Theorem installed:exists sss:list(list(list RecursiveMinor.Slot)),
  exists out:EnvModel(mkEnv(CIRec cv(InductiveBlocks.rs_mI rc)(InductiveBlocks.rs_rP rc)storedRules::env_consts env2)(env_tables env2)),
  EnvironmentGrowth.Grows env2 cval2(mkEnv(CIRec cv(InductiveBlocks.rs_mI rc)(InductiveBlocks.rs_rP rc)storedRules::env_consts env2)(env_tables env2))(em_cval out) /\
  forall phi,em_cval out(cv_name cv)phi=FrozenBlockRecursor.value C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(Level_eval phi(genElim g))
    (BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)(fun m j=>nth j(nth m sss[])[])m.
Proof.
  destruct(FiniteAcceptedSlots.family C M H cval1 env1 env2(fun _=>0)ops ctx holes p cvs ids ctors outs dss g rd initial ms
    context_run alignment classes_run normals_run classctors_run unique names_unique(whnf(fun _=>0))arity scoped)as[sss hslots].
  exists sss;exists(NamedBlockRecursor.installed C M H env0 env1 env2 model0 model1 model2 ops rawp p isRec cvs ctx holes g pre isorts ids dss base
    block_run context_run growth01 growth12 defeq types gen_params gen_np prefix_run resolved declared
    sort_declared indices_declared metadata assignments ctors outs sortss rd initial ms prop large
    (fun m j=>nth j(nth m sss[])[])gen_classes gen_slots classes_run normals_run classctors_run alignment unique
    (FormerCheckFacts.name_nodup_true _ names_unique)ctor_runs levels ctor_support ctor_declared ctor_values
    defeq_current types_current whnf scoped arity graded index_props hslots formerTys gen_types former_types index_fields sized
    OccChoice TupleExt TreeMeta regime prefix_eq prefix_scope infer_calls sort_calls c m rc incoming cv storedRules own_member member type_run);split.
  - exact(NamedBlockRecursor.growth C M H env0 env1 env2 model0 model1 model2 ops rawp p isRec cvs ctx holes g pre isorts ids dss base
    block_run context_run growth01 growth12 defeq types gen_params gen_np prefix_run resolved declared
    sort_declared indices_declared metadata assignments ctors outs sortss rd initial ms prop large
    (fun m j=>nth j(nth m sss[])[])gen_classes gen_slots classes_run normals_run classctors_run alignment unique
    (FormerCheckFacts.name_nodup_true _ names_unique)ctor_runs levels ctor_support ctor_declared ctor_values
    defeq_current types_current whnf scoped arity graded index_props hslots formerTys gen_types former_types index_fields sized
    OccChoice TupleExt TreeMeta regime prefix_eq prefix_scope infer_calls sort_calls c m rc incoming cv storedRules own_member member type_run).
  - exact(NamedBlockRecursor.assigned C M H env0 env1 env2 model0 model1 model2 ops rawp p isRec cvs ctx holes g pre isorts ids dss base
    block_run context_run growth01 growth12 defeq types gen_params gen_np prefix_run resolved declared
    sort_declared indices_declared metadata assignments ctors outs sortss rd initial ms prop large
    (fun m j=>nth j(nth m sss[])[])gen_classes gen_slots classes_run normals_run classctors_run alignment unique
    (FormerCheckFacts.name_nodup_true _ names_unique)ctor_runs levels ctor_support ctor_declared ctor_values
    defeq_current types_current whnf scoped arity graded index_props hslots formerTys gen_types former_types index_fields sized
    OccChoice TupleExt TreeMeta regime prefix_eq prefix_scope infer_calls sort_calls c m rc incoming cv storedRules own_member member type_run).
Qed.
End Minor.
End ConstructedNamedRecursor.
Print Assumptions ConstructedNamedRecursor.installed.
