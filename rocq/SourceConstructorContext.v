(** The actual constructed former/constructor stages provide the full
    signed external-family context in the constructor environment. All
    context reindexing conditions are derived from this same Result and
    the prior stored foundation; no fresh semantic model is substituted. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot NestedPosDeriv SourceNodeRuns NestedPosRecords
  NestedPosReindex NestedContextReindex NestedContextLookup NestedContextRecords SourceExternalContextGrowth
  NestedPassFacts NestedConstructorConstruction EnvironmentGrowth SourceModelExtension
  SourceSignedFoundation SourceStoredFoundation SourceSignedContext StoredPresentationVisibility
  StoredContainerCoverage StoredContainerGrowth StoredCoverageTransport StoredSignatureCoverage
  StoredFormerSyntax StoredCtorCoverage StoredFormerLevels FormerOutsideLookup FormerLookupFacts ConstructorBasisFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructorContext.
Import BlockInstallation BlockPositivity UniformBlockInstall NestedPositivity.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q out result).
Local Abbreviation data:=(NestedConstructorConstruction.data C M H env old mode fuel decl raw q out result).
Local Abbreviation facts:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation oldstate:=(SourceSignedFoundation.stored C M H env old prior).
Local Abbreviation oldrecorded:=(SourceStoredFoundation.stored C M H env old oldstate).
Local Abbreviation blocks:=(SourceStoredFoundation.blocks C M H env old oldstate).
Definition environment:=InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q).
Definition context:=NestedContextReindex.withFind ctx(Env_find environment).
Lemma former_run:checkBlockInds(CoreKnot.opsAt mode fuel)env raw(InductiveBlocks.blockRawRec raw)=
  ret(passEnv q,(passFormers q,passShape q)).
Proof. exact(NestedPassFacts.formers _ _ _ _ _ _ _ facts). Qed.
Lemma context_run:blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes).
Proof. exact(NestedPassFacts.context _ _ _ _ _ _ _ facts). Qed.
Theorem first_extension:SourceModelExtension.Holds env(em_cval old)(passEnv q)(em_cval first).
Proof. apply SourceModelExtension.grows;exact(NestedConstructorConstruction.first_growth C M H env old mode fuel decl raw q out result). Qed.
Theorem constructor_extension:SourceModelExtension.Holds(passEnv q)(em_cval first)environment(em_cval middle).
Proof. apply SourceModelExtension.grows;exact(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl raw q out result). Qed.
Theorem extension:SourceModelExtension.Holds env(em_cval old)environment(em_cval middle).
Proof. eapply SourceModelExtension.trans;[exact first_extension|exact constructor_extension]. Qed.
Lemma no_new:NestedContextLookup.NoNewInd(ctxFind ctx)(Env_find environment).
Proof.
  rewrite(FormerLookupFacts.context_find _ _ _ _ _ context_run);intros n cv caps found.
  exact(ConstructorBasisFacts.block_back(passCtors q)(ctxNumParams ctx)(passEnv q)n(CIInd cv caps)I found).
Qed.
Lemma lookup_growth:NestedContextLookup.Extends(ctxFind ctx)(Env_find environment).
Proof. rewrite(FormerLookupFacts.context_find _ _ _ _ _ context_run);exact(SourceModelExtension.lookup _ _ _ _ constructor_extension). Qed.
Lemma complete:forall n cv caps,ctxFind ctx n=Some(CIInd cv caps)->Name_mem n(ctxNames ctx)=false->
  Forall(fun c=>exists ci,ctxFind ctx c=Some ci)(caps_ctors caps).
Proof.
  exact(SourceExternalContextGrowth.complete env(passEnv q)(CoreKnot.opsAt mode fuel)raw(InductiveBlocks.blockRawRec raw)
    (passFormers q)(passShape q)ctx holes former_run context_run
    (SourceModelExtension.lookup _ _ _ _ first_extension)(SourceStoredFoundation.constructor_names C M H env old oldstate)).
Qed.
Lemma separated:forall n cv caps,ctxFind ctx n=Some(CIInd cv caps)->Name_mem n(ctxNames ctx)=false->n<>quotName->
  Forall(fun c=>Name_mem c(ctxNames ctx)=false)(caps_all caps).
Proof.
  apply(SourceExternalContextGrowth.separated V env(passEnv q)(CoreKnot.opsAt mode fuel)raw(InductiveBlocks.blockRawRec raw)
    (passFormers q)(passShape q)ctx holes blocks former_run context_run).
  - exact(SourceStoredFoundation.families C M H env old oldstate).
  - exact(SourceStoredFoundation.metadata C M H env old oldstate).
  - intros datum member;exact(StoredContainerCoverage.names_length C M H(em_cval old)
      (StoredPresentationVisibility.presentations C M H env(em_cval old)oldrecorded)datum member).
Qed.
Theorem observations:
  (forall n,NestedContextReindex.indView(ctxFind ctx n)=NestedContextReindex.indView(Env_find environment n)) /\
  (forall n,Name_mem n(ctxNames ctx)=false->nestContainer ctx n=nestContainer context n) /\
  (forall n,Name_mem n(ctxNames ctx)=false->n<>quotName->forall np,
    groupCtors ctx np(n::nestFrameMates ctx n)=groupCtors context np(n::nestFrameMates ctx n)).
Proof.
  split;[apply NestedContextLookup.ind_view;[exact lookup_growth|exact no_new]|split].
  - exact(NestedContextLookup.container ctx(Env_find environment)lookup_growth no_new complete).
  - exact(NestedContextLookup.group_mates ctx(Env_find environment)lookup_growth no_new complete separated).
Qed.
Theorem derivation:forall checkOps checkedEnv j ts,PosD checkOps checkedEnv ctx j ts<->PosD checkOps checkedEnv context j ts.
Proof. intros;destruct observations as[inds[containers groups]];apply NestedContextReindex.derivation_iff;assumption. Qed.
Theorem tree_records:forall checkOps checkedEnv table ts,SourceNodeRuns.Forest checkOps checkedEnv ctx ts->
  NestedPosRecords.TreeRec checkOps checkedEnv ctx table ts<->NestedPosRecords.TreeRec checkOps checkedEnv context table ts.
Proof. intros;destruct observations as[inds[containers groups]];apply NestedContextRecords.trees;assumption. Qed.
Theorem replay:forall checkOps j ts,PosD checkOps(passEnv q)ctx j ts<->
  PosD(NestedPosReindex.pinned checkOps(passEnv q))environment context j ts.
Proof.
  intros;rewrite <-(derivation(NestedPosReindex.pinned checkOps(passEnv q))environment j ts).
  apply NestedPosReindex.reindex.
Qed.
Theorem replay_records:forall checkOps table ts,SourceNodeRuns.Forest checkOps(passEnv q)ctx ts->
  NestedPosRecords.TreeRec checkOps(passEnv q)ctx table ts<->
  NestedPosRecords.TreeRec(NestedPosReindex.pinned checkOps(passEnv q))environment context table ts.
Proof.
  intros checkOps table ts checked;rewrite <-(NestedPosReindex.tree_records checkOps(passEnv q)environment context table ts).
  apply tree_records;exact checked.
Qed.
Definition signed:SourceSignedContext.Holds C M H environment(em_cval middle)context.
Proof.
  refine({|SourceSignedContext.recorded:=StoredPresentationVisibility.transport C M H env environment(em_cval old)(em_cval middle)extension oldrecorded|}).
  - change(StoredContainerCoverage.Cover environment context blocks);constructor.
    + intro n;reflexivity.
    + intros n cv caps found outside nonquot.
      assert(old_found:Env_find env n=Some(CIInd cv caps)).
      { pose proof(no_new n cv caps found)as former_found.
        rewrite(FormerLookupFacts.context_find _ _ _ _ _ context_run)in former_found.
        rewrite(FormerOutsideLookup.checked _ _ _ _ _ _ _ _ _ former_run context_run n outside)in former_found;exact former_found. }
      exact(SourceStoredFoundation.families C M H env old oldstate n cv caps old_found nonquot).
    + intros datum recorded.
      exact(StoredContainerGrowth.block env environment(StoredCoverageTransport.context env)context
        (SourceModelExtension.lookup _ _ _ _ extension)(fun _=>eq_refl)(fun _=>eq_refl)
        (SourceStoredFoundation.constructor_names C M H env old oldstate)V datum
        (SourceStoredFoundation.metadata C M H env old oldstate(StoredCoverageTransport.context env)(fun _=>eq_refl)datum recorded)).
  - change(StoredSignatureCoverage.Holds C M H blocks(em_cval middle)).
    eapply StoredSignatureCoverage.extension;[exact extension| |exact(SourceSignedFoundation.signatures C M H env old prior)].
    intros datum member;exact(StoredPresentationVisibility.visible C M H env(em_cval old)oldrecorded datum member).
  - change(StoredFormerSyntax.Coverage environment(em_cval middle)blocks).
    exact(StoredFormerSyntax.coverage_extension _ _ _ _ _ extension(SourceSignedFoundation.former_syntax C M H env old prior)).
  - change(StoredCtorCoverage.Holds C M H environment blocks).
    exact(StoredCtorCoverage.extension C M H env environment(SourceModelExtension.lookup _ _ _ _ extension)_
      (SourceSignedFoundation.constructor_readings C M H env old prior)).
  - change(StoredFormerLevels.Coverage environment(em_cval middle)blocks).
    exact(StoredFormerLevels.coverage_extension _ _ _ _ _ extension(SourceSignedFoundation.former_levels C M H env old prior)).
  - exact(SourceStoredFoundation.widths C M H env old oldstate).
  - exact(SourceStoredFoundation.level_syntax C M H env old oldstate).
Defined.
End Constructed.
End SourceConstructorContext.
Print Assumptions SourceConstructorContext.signed.
Print Assumptions SourceConstructorContext.derivation.
