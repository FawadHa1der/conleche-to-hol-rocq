(** The actual generated-RHS inference environment receives the constructed
    graph values and all checker services from the accepted constructor
    stage. Its new rules remain empty during inference; this theorem does
    not assume the final new iota contracts. Old data and recursor laws come
    from the general installed invariant, including prior inductive blocks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockHoleFacts FormerCheckFacts FormerLookupFacts
  ConstructorGroupFacts CtorDataExtraction FlatBlockAccess FlatRecordedData HoleAcc RecursiveMinor U4Slots
  AcceptedIndexBounds AcceptedMotiveRange CurriedFormerInstall CurriedConstructorInstall SourceFrame SourceScopes SourceInstalledInvariant SourceResolveStored SourceResolveMajor SourceResolveSyntax GeneralRecursorWitnessStage
  SourceLargeRecursorBatch SourceRecursorWitness SourceFlatPrefixScope CoreKnot EnvironmentGrowth.
From ConLeche Require Import GeneratedSlotModel GeneratedSlotList
  ProjectionPoint CoreReduction SourceKnot SourceClaims SourcePartialKnot GeneralConstructorKnot
  SourceDataInvariant SourceTablePresence SourceProjectionInvariant SourceTemporaryData SourceModelExtension
  BareRecursorModel BareRecursorGrowth BareRecursorKnot CheckedRuleTyping SignatureReading BlockRecursorFacts ResolvedReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBareRuleTyping.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Module S:=GeneralRecursorWitnessStage.
Module W:=SourceRecursorWitness.
Section Stage.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1:Env)(model0:EnvModel env0)(mode:CheckMode)(fuel:nat)
  (rawp p:B.BlockShape)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (indexRows:list(list Level))(ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))
  (dss:list(list FlatBlockAccessibility.CtorDatum))(sortss:list(list(list Level)))(sourceNp:nat)(sourceDecl:list ConstantInfo).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Local Abbreviation isRec:=(B.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs B.defaultCV)).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Hypothesis shape_run:B.blockShape sourceNp sourceDecl=Some rawp.
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis names_unique:NoDup(ctxNames ctx).
Hypothesis ctor_unique:Name_nodup(map(fun ca=>cv_name(fst ca))(concat ctors))=true.
Hypothesis old:SourceInstalledInvariant.Holds C M H env0 model0.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(B.bs_members p)cvs)=ret(ctors,sortss).
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors outs=ret tt.
Hypothesis old_stored:SourceResolveStored.Stored env0.
Hypothesis old_heads:SourceResolveMajor.Installed env0.
Hypothesis old_projections:SourceResolveSyntax.Projections env0.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (TreeMeta:P.Meta(Accessibility.BT V)).
Definition model1:=S.model1 C M H env0 env1 model0 mode fuel rawp p cvs ctx holes indexRows dss
  block_run context_run names_unique old verified.
Definition env2:=B.consBlockCtors(ctxNumParams ctx)ctors env1.
Definition stage:=S.stage12 C M H env0 env1 model0 mode fuel rawp p cvs ctx holes indexRows ctors outs dss sortss sourceNp sourceDecl
  shape_run block_run context_run names_unique ctor_unique old verified alignment groups_run abs_run old_stored old_heads old_projections OccChoice TupleExt TreeMeta.
Definition model2:EnvModel env2:=projT1 stage.
Lemma growth01:EnvironmentGrowth.Grows env0(em_cval model0)env1(em_cval model1).
Proof. apply S.growth01. Qed.
Lemma growth12:EnvironmentGrowth.Grows env1(em_cval model1)env2(em_cval model2).
Proof. exact(proj1(projT2 stage)). Qed.
Lemma former_values:forall m name,nth_error(ctxNames ctx)m=Some name->forall phi,
  em_cval model1 name phi=CurriedFormerInstallation.curried C M H(em_cval model0)env0 phi ctx
    (Level_eval phi(ctxSort ctx))(fun q=>Level_eval phi(isorts q))ids(fun q=>nth q dss[])base
    (AcceptedMotiveRange.parameters cvs ctx m)m.
Proof. apply S.assignments. Qed.
Lemma constructor_values:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf) /\forall phi,
  em_cval model2(cv_name cv)phi=CurriedConstructorInstallation.curried C M H(em_cval model1)env1 phi ctx
    (Level_eval phi(ctxSort ctx))(fun q=>Level_eval phi(isorts q))ids(fun q=>nth q dss[])base
    (FormerCheckFacts.parameters(ctxNumParams ctx)cv)m j.
Proof. exact(proj2(projT2 stage)). Qed.
Lemma constructor_lookups:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf).
Proof. intros m cs hm j cv nf hj;exact(proj1(constructor_values m cs hm j cv nf hj)). Qed.
Variables(rd:ClassRead)(initial:list TargetMajor)(nested:bool)(block:list ConstantInfo)
  (out:list(ConstantVal*(TargetMajor*list Expr)))(g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:W.Facts ops env2 p nested(ctxParams ctx)(FlatRecordedData.block ctx ctors dss)rd initial cvs block out g pre gens.
Local Definition types_run:=W.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts.
Local Definition rules_run:=W.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts.
Local Abbreviation envR:=(classFeR p(genClasses g)gens(readClasses rd)env2).
Local Abbreviation env3:=(consBlockRecsT(Env_find env2)p 0 out env2).
Variable final:EnvModel env3.
Hypothesis growth23:EnvironmentGrowth.Grows env2(em_cval model2)env3(em_cval final).
Definition rhsModel:EnvModel envR:=BareRecursorModel.installed ops env2 envR g(classRecOf(readClasses rd)gens)
  gens(readClasses rd)out p rules_run final.
Lemma growthR:EnvironmentGrowth.Grows env2(em_cval model2)envR(em_cval rhsModel).
Proof. exact(BareRecursorGrowth.installed _ _ _ _ _ _ _ _ _ rules_run model2 final growth23). Qed.
Local Definition total_growth:=EnvironmentGrowth.grows_trans growth01 growth12.
Local Definition extension:=SourceModelExtension.grows _ _ _ _ total_growth.
Local Definition old_data:=SourceInstalledInvariant.data C M H env0 model0 old.
Lemma table_presence:SourceTablePresence.Holds env2.
Proof. exact(proj1(SourceTemporaryData.tables _ _ _ _ total_growth(SourceDataInvariant.table_presence _ _ old_data))). Qed.
Lemma projection_names:SourceProjectionInvariant.ConstructorNames env2.
Proof.
  intros n i entry hf.
  rewrite(proj2(SourceTemporaryData.tables _ _ _ _ total_growth(SourceDataInvariant.table_presence _ _ old_data))n i)in hf.
  apply(ResolvedReading.resolved_extend env0 env2(SourceModelExtension.lookup _ _ _ _ extension)).
  exact(SourceDataInvariant.projection_constructors _ _ old_data n i entry hf).
Qed.
Theorem sound:forall phi nextmode nextfuel,verifiedChecks nextmode=true->
  SourceKnot.Sound envR rhsModel phi(CoreKnot.pureKnot nextmode nextfuel).
Proof.
  intros phi nextmode nextfuel hv.
  apply(@BareRecursorKnot.sound V ST(@from_core V C M H)env2 model2 ops p g(B.blockK p)(B.bs_recs p)
    (map B.rs_cvR(B.bs_recs p))gens(readClasses rd)(genClasses g)types_run rhsModel growthR).
  - apply SourcePartialKnot.nat_capability.
    eapply GeneralConstructorKnot.whole2;eauto using growth12,constructor_lookups.
  - eapply GeneralConstructorKnot.scopes2;eauto using growth12,constructor_lookups.
  - eapply GeneralConstructorKnot.structural2;eauto using growth12,constructor_lookups.
  - eapply GeneralConstructorKnot.wf2;eauto using growth12,constructor_lookups.
  - exact table_presence.
  - eapply GeneralConstructorKnot.projection_scope2;eauto using growth12,constructor_lookups.
  - exact projection_names.
  - eapply GeneralConstructorKnot.projection_types2;eauto using growth12,constructor_lookups.
  - eapply GeneralConstructorKnot.projection_fields2;eauto using growth12,constructor_lookups.
  - eapply GeneralConstructorKnot.eta2;eauto using growth12,constructor_lookups.
  - eapply GeneralConstructorKnot.units2;eauto using growth12,constructor_lookups.
  - eapply GeneralConstructorKnot.recursors2;eauto using growth12,constructor_lookups.
  - exact hv.
Qed.
Theorem infer:forall phi e ty,opInfer ops envR 0 e=ret ty->SourceClaims.Full envR rhsModel phi 0 e ty.
Proof. intros phi e ty hr;exact(SourceKnot.infer_sound envR rhsModel phi _ (sound phi mode fuel verified)0 e ty hr). Qed.
Theorem frozen:forall phi envT cv n rhs anchor,BlockRecursorFacts.RuleChecked ops envT envR cv n rhs->forall rho,
  WellDenoted(em_cval final)env3 phi rho rhs /\
  interp(em_cval final)env3 phi rho rhs=interp(em_cval final)env3 phi anchor rhs.
Proof.
  intros phi envT cv n rhs anchor hr rho.
  exact(CheckedRuleTyping.frozen envR env3 rhsModel ops phi
    (BareRecursorModel.checked _ _ _ _ _ _ _ _ _ rules_run)(infer phi)envT cv n rhs anchor hr rho).
Qed.
End Stage.
End GeneralBareRuleTyping.
Print Assumptions GeneralBareRuleTyping.frozen.
