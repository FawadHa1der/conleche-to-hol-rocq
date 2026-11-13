(** Actual basis installation preserves both the complete stored checker
    foundation and every typed former signature, in one returned model. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall SourceFoundation SourceStoredFoundation SourceSignedFoundation SourceStoredBasisTransition
  SourceBasisStage SourceBasisStored SourceBasisCoverage SourceBasisSignatureCoverage SourceBasisSyntaxCoverage StoredBasisModelGrowth
  StoredLfpDatum StoredContainerCoverage StoredPresentationVisibility StoredSignatureCoverage StoredFormerSyntax
  StoredCtorCoverage SourceBasisCtorCoverage SourceModelExtension StoredFormerLevels SourceBasisLevels StoredLevelSyntax SourceBasisLevelSyntax SourceBasisEtaBuilder SourceBasisRuntimeCoverage StoredConstructorRuntime.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSignedBasis.
Import BlockInstallation.
Module PV:=StoredPresentationVisibility.
Module Pn:=StoredContainerCoverage.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition step:forall env(model:EnvModel env),SourceSignedFoundation.State C M H env model->forall kind next,
  SourceBasisStage.check env kind=ret next->{nextModel:EnvModel next & SourceSignedFoundation.State C M H next nextModel}.
Proof.
  intros env model signed kind next run.
  pose(old:=SourceSignedFoundation.stored C M H env model signed).
  pose(foundation:=SourceStoredFoundation.foundation C M H env model old).
  pose(stored:=SourceStoredFoundation.stored C M H env model old).
  pose proof(SourceStoredBasisTransition.step_blocks C M H env model foundation stored kind next run)as blocks.
  pose proof(StoredBasisModelGrowth.step C M H env model foundation stored kind next run)as growth.
  destruct(SourceStoredBasisTransition.step C M H env model foundation stored kind next run)as[nextModel[nextFoundation nextStored]]eqn:result.
  change(Pn.blocks C M H(em_cval nextModel)(PV.presentations C M H next(em_cval nextModel)nextStored)=
    SourceStoredFoundation.blocks C M H env model old++SourceBasisStored.blocks C M H kind)in blocks.
  destruct(SourceBasisCoverage.step C M H env kind next(SourceStoredFoundation.blocks C M H env model old)run
    (SourceStoredFoundation.constructor_names C M H env model old)(SourceStoredFoundation.families C M H env model old)(SourceStoredFoundation.metadata C M H env model old))as[names[families metadata]].
  pose(state := (ltac:(
    refine({|SourceStoredFoundation.foundation:=nextFoundation;SourceStoredFoundation.stored:=nextStored;SourceStoredFoundation.constructor_names:=names|});
    [rewrite blocks;exact families|rewrite blocks;exact metadata|
     change(forall datum,In datum(Pn.blocks C M H(em_cval nextModel)(PV.presentations C M H next(em_cval nextModel)nextStored))->
       StoredLfpDatum.width datum=StoredLfpDatum.members datum);
     rewrite blocks;intros datum inside;apply in_app_iff in inside as[inside|inside];
     [exact(SourceStoredFoundation.widths C M H env model old datum inside)|exact(proj2(SourceBasisStored.shape C M H kind datum inside))]|
     change(forall datum,In datum(Pn.blocks C M H(em_cval nextModel)(PV.presentations C M H next(em_cval nextModel)nextStored))->StoredLevelSyntax.Holds datum);
     rewrite blocks;intros datum inside;apply in_app_iff in inside as[inside|inside];
     [exact(SourceStoredFoundation.level_syntax C M H env model old datum inside)|exact(SourceBasisLevelSyntax.holds C M H kind datum inside)]]) : SourceStoredFoundation.State C M H next nextModel)).
  exists nextModel;refine({|SourceSignedFoundation.stored:=state|}).
  - change(StoredSignatureCoverage.Holds C M H(Pn.blocks C M H(em_cval nextModel)
      (PV.presentations C M H next(em_cval nextModel)nextStored))(em_cval nextModel)).
    rewrite blocks;apply StoredSignatureCoverage.append.
    + eapply StoredSignatureCoverage.extension;[exact growth| |exact(SourceSignedFoundation.signatures C M H env model signed)].
      intros datum member;exact(PV.visible C M H env(em_cval model)stored datum member).
    + exact(SourceBasisSignatureCoverage.loaded C M H next nextModel kind(SourceStoredBasisTransition.loaded env kind next run)).
  - change(StoredFormerSyntax.Coverage next(em_cval nextModel)(Pn.blocks C M H(em_cval nextModel)
      (PV.presentations C M H next(em_cval nextModel)nextStored))).
    rewrite blocks;apply StoredFormerSyntax.coverage_append.
    + exact(StoredFormerSyntax.coverage_extension env(em_cval model)next(em_cval nextModel)_ growth
        (SourceSignedFoundation.former_syntax C M H env model signed)).
    + exact(SourceBasisSyntaxCoverage.loaded C M H next nextModel kind(SourceStoredBasisTransition.loaded env kind next run)).
  - change(StoredCtorCoverage.Holds C M H next(Pn.blocks C M H(em_cval nextModel)
      (PV.presentations C M H next(em_cval nextModel)nextStored))).
    rewrite blocks;apply StoredCtorCoverage.append.
    + exact(StoredCtorCoverage.extension C M H env next(SourceModelExtension.lookup _ _ _ _ growth)_
        (SourceSignedFoundation.constructor_readings C M H env model signed)).
    + exact(SourceBasisCtorCoverage.loaded C M H next kind(SourceStoredBasisTransition.loaded env kind next run)).
  - change(StoredFormerLevels.Coverage next(em_cval nextModel)(Pn.blocks C M H(em_cval nextModel)
      (PV.presentations C M H next(em_cval nextModel)nextStored))).
    rewrite blocks;apply StoredFormerLevels.coverage_append.
    + exact(StoredFormerLevels.coverage_extension env(em_cval model)next(em_cval nextModel)_ growth
        (SourceSignedFoundation.former_levels C M H env model signed)).
    + exact(SourceBasisLevels.loaded C M H next nextModel(SourceFoundation.semantic C M H next nextModel nextFoundation)
        kind(SourceStoredBasisTransition.loaded env kind next run)).
  - exact(SourceBasisEtaBuilder.checked env(em_cval model)kind next(em_cval nextModel)run growth
      (SourceSignedFoundation.eta_builders C M H env model signed)).
  - change(StoredConstructorRuntime.Coverage C M H next(em_cval nextModel)(Pn.blocks C M H(em_cval nextModel)
      (PV.presentations C M H next(em_cval nextModel)nextStored))).
    rewrite blocks;apply StoredConstructorRuntime.coverage_append.
    + exact(StoredConstructorRuntime.coverage_extension C M H env(em_cval model)next(em_cval nextModel)_ growth
        (SourceSignedFoundation.constructor_runtime C M H env model signed)).
    + exact(SourceBasisRuntimeCoverage.loaded C M H next nextModel(SourceFoundation.semantic C M H next nextModel nextFoundation)
        kind(SourceStoredBasisTransition.loaded env kind next run)).
Defined.
End Basis.
End SourceSignedBasis.
Print Assumptions SourceSignedBasis.step.
